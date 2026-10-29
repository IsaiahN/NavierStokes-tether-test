/-
Copyright (c) 2026 Tomy Verreault. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tomy Verreault, Isaiah Nwukor
-/
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Structure of the 3D Navier-Stokes Equations

Author: Tomy Verreault (Spockoo)
ORCID: 0009-0007-1990-5271
GitHub: https://github.com/spockoo

Source: "Top-Down Formalization of Global Smoothness for 3D Incompressible
Navier-Stokes Equations in Lean 4: A Modular Verification via
Beale-Kato-Majda & Calderón-Zygmund Estimates"
Zenodo, v3, 22 September 2026.
Record: https://zenodo.org/records/22902768
License: CC BY 4.0 / MIT
Note: Formalization developed with the assistance of Gemini AI.

Modified for the Tether composition:
- `NavierStokes3DSystem` now includes the momentum equation, and
  `VorticityTransportEquation` includes the advection term (u · ∇)ω.
- The original `Biot_Savart_Lnorm_Bound` axiom is removed: it is false, and
  `not_biot_savart_pointwise_bound` below proves this.
- The gradient bound now has a conclusion that is uniform in time, with the
  Biot-Savart control taken as an explicit hypothesis about the solution.
- That hypothesis is refused by `biotSavartControl_iff_gradient_bound`: under a
  vorticity bound it is equivalent to the conclusion, so the conditional step has
  no content. The non-circular replacement is the Beale-Kato-Majda logarithmic
  estimate ‖∇u‖_∞ ≤ C(1 + ‖ω‖_∞ log(e + ‖u‖_{H^s})), s > 5/2, which needs
  Calderón-Zygmund theory and is not formalized.

This file provides the conditional step: if the vorticity is uniformly bounded
on [0,T] and the solution satisfies a pointwise Biot-Savart control, then the
velocity gradient is uniformly bounded on [0,T]. The actual Beale-Kato-Majda
theorem (integral hypothesis ∫₀ᵀ ‖ω‖_∞ dt < ∞, proved via a logarithmic Sobolev
inequality and Gronwall) is not formalized here.
-/

open Real Set

-- 1. NOTATIONS AND VECTOR SPACES
notation "g" => EuclideanSpace ℝ (Fin 3)
notation "gg" => Matrix (Fin 3) (Fin 3) ℝ

/-- Directional partial derivative e_i of a vector field -/
noncomputable def partial_deriv (u : ℝ → g → g) (i : Fin 3) (x : g) : g :=
  fderiv ℝ (u 0) x (EuclideanSpace.single i 1)

/-- Divergence of a velocity field (∇ · u) -/
noncomputable def div_3d (u : g → g) (x : g) : ℝ :=
  (partial_deriv (fun _ => u) 0 x 0) + (partial_deriv (fun _ => u) 1 x 1) +
    (partial_deriv (fun _ => u) 2 x 2)

/-- Kinematic incompressibility condition (∇ · u = 0) -/
def IsIncompressible (u : g → g) : Prop :=
  ∀ x : g, div_3d u x = 0

/-- Curl (ω = ∇ × u) -/
noncomputable def curl_3d (u : g → g) (x : g) : g :=
  WithLp.toLp 2
    ![ (partial_deriv (fun _ => u) 1 x 2) - (partial_deriv (fun _ => u) 2 x 1),
       (partial_deriv (fun _ => u) 2 x 0) - (partial_deriv (fun _ => u) 0 x 2),
       (partial_deriv (fun _ => u) 0 x 1) - (partial_deriv (fun _ => u) 1 x 0) ]

/-- Strain rate tensor S_ij = (1/2)(∂_i u_j + ∂_j u_i) -/
noncomputable def strain_tensor (u : g → g) (x : g) : gg :=
  fun i j => (1 / 2) * (partial_deriv (fun _ => u) i x j + partial_deriv (fun _ => u) j x i)

-- 2. DIFFERENTIAL OPERATORS AND 3D NAVIER-STOKES PDE

/-- Canonical basis vector e_j of g -/
noncomputable def basisVec3 (j : Fin 3) : g :=
  WithLp.toLp 2 (Pi.single j (1 : ℝ))

/-- Gradient of a scalar field f : g → ℝ -/
noncomputable def gradScalar (f : g → ℝ) (x : g) : g :=
  WithLp.toLp 2
    ![ fderiv ℝ f x (basisVec3 0),
       fderiv ℝ f x (basisVec3 1),
       fderiv ℝ f x (basisVec3 2) ]

/-- Vector Laplacian Δf of a field f : g → g -/
noncomputable def laplacianVec (f : g → g) (x : g) : g :=
  ∑ j : Fin 3, fderiv ℝ (fun y => fderiv ℝ f y (basisVec3 j)) x (basisVec3 j)

/-- Advection term (v · ∇)field -/
noncomputable def advection (v : g → g) (field : g → g) (x : g) : g :=
  ∑ j : Fin 3, v x j • fderiv ℝ field x (basisVec3 j)

/-- 3D NAVIER-STOKES EQUATIONS (FEFFERMAN / CLAY):
    ∇ · u = 0 and ∂ₜu + (u · ∇)u = -∇p + νΔu. -/
def NavierStokes3DSystem (u : ℝ → g → g) (p : ℝ → g → ℝ) (nu : ℝ) (_h_nu : 0 < nu) : Prop :=
  (∀ t, IsIncompressible (u t)) ∧
    ∀ t x, deriv (fun s => u s x) t + advection (u t) (u t) x =
      -gradScalar (p t) x + nu • laplacianVec (u t) x

/-- VORTICITY TRANSPORT EQUATION AND VECTOR STRETCHING:
    ∂ₜω + (u · ∇)ω = Sω + νΔω. -/
def VorticityTransportEquation (u : ℝ → g → g) (omega : ℝ → g → g) (nu : ℝ) (_h_nu : 0 < nu) :
    Prop :=
  ∀ t x,
    let S := strain_tensor (u t) x
    let stretching_term : g :=
      WithLp.toLp 2
        ![ S 0 0 * omega t x 0 + S 0 1 * omega t x 1 + S 0 2 * omega t x 2,
           S 1 0 * omega t x 0 + S 1 1 * omega t x 1 + S 1 2 * omega t x 2,
           S 2 0 * omega t x 0 + S 2 1 * omega t x 1 + S 2 2 * omega t x 2 ]
    deriv (fun s => omega s x) t + advection (u t) (omega t) x =
      stretching_term + nu • laplacianVec (omega t) x

-- 3. NO POINTWISE BIOT-SAVART BOUND HOLDS FOR ALL DIVERGENCE-FREE FIELDS

/-- u(x) = (x₀² - x₁², -2x₀x₁, 0): the gradient of the harmonic function x₀³/3 - x₀x₁².
    It is divergence-free and curl-free, but its velocity gradient is unbounded. -/
noncomputable def harmonicField (x : g) : g :=
  (x 0 ^ 2 - x 1 ^ 2) • EuclideanSpace.single 0 1 + (-(2 * x 0 * x 1)) • EuclideanSpace.single 1 1

lemma fderiv_harmonicField (x v : g) :
    fderiv ℝ harmonicField x v =
      (2 * x 0 * v 0 - 2 * x 1 * v 1) • EuclideanSpace.single 0 1 +
        (-(2 * (v 0 * x 1 + x 0 * v 1))) • EuclideanSpace.single 1 1 := by
  have h0 : ∀ y : g, HasFDerivAt (fun z : g => z 0) (EuclideanSpace.proj 0 : g →L[ℝ] ℝ) y :=
    fun y => (EuclideanSpace.proj 0 : g →L[ℝ] ℝ).hasFDerivAt
  have h1 : ∀ y : g, HasFDerivAt (fun z : g => z 1) (EuclideanSpace.proj 1 : g →L[ℝ] ℝ) y :=
    fun y => (EuclideanSpace.proj 1 : g →L[ℝ] ℝ).hasFDerivAt
  have h := ((((h0 x).pow 2).sub ((h1 x).pow 2)).smul_const
      (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    ((((h0 x).const_mul 2).mul (h1 x)).neg.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
  have h' : HasFDerivAt harmonicField _ x := h
  rw [h'.fderiv]
  ext i
  fin_cases i <;> simp
  ring

lemma harmonicField_partial (x : g) (i k : Fin 3) :
    partial_deriv (fun _ => harmonicField) i x k =
      (2 * x 0 * (if i = 0 then 1 else 0) - 2 * x 1 * (if i = 1 then 1 else 0)) *
          (if k = 0 then 1 else 0) +
        (-(2 * ((if i = 0 then 1 else 0) * x 1 + x 0 * (if i = 1 then 1 else 0)))) *
          (if k = 1 then 1 else 0) := by
  simp only [partial_deriv, fderiv_harmonicField]
  fin_cases i <;> fin_cases k <;> simp

lemma harmonicField_incompressible : IsIncompressible harmonicField := by
  intro x
  simp only [div_3d, harmonicField_partial]
  simp

lemma curl_harmonicField (x : g) : curl_3d harmonicField x = 0 := by
  ext k
  simp only [curl_3d, harmonicField_partial]
  fin_cases k <;> simp

lemma norm_fderiv_harmonicField (x : g) : 2 * |x 0| ≤ ‖fderiv ℝ harmonicField x‖ := by
  have h := (fderiv ℝ harmonicField x).le_opNorm (EuclideanSpace.single 0 1)
  have h2 := PiLp.norm_apply_le (fderiv ℝ harmonicField x (EuclideanSpace.single 0 1)) 0
  have hc : fderiv ℝ harmonicField x (EuclideanSpace.single 0 1) 0 = 2 * x 0 := by
    rw [fderiv_harmonicField]
    simp
  rw [hc, Real.norm_eq_abs, abs_mul, abs_two] at h2
  simp at h
  linarith

/-- The pointwise Biot-Savart bound that the original file assumed as the axiom
    `Biot_Savart_Lnorm_Bound` is false (and so made the file inconsistent):
    `harmonicField` is divergence-free and curl-free, yet its gradient is unbounded. -/
theorem not_biot_savart_pointwise_bound :
    ¬ ∀ (u : ℝ → g → g) (omega : ℝ → g → g),
        (∀ t x, curl_3d (u t) x = omega t x) → (∀ t, IsIncompressible (u t)) →
        ∃ C : ℝ, 0 < C ∧ ∀ t, ∃ N_t : ℝ, 0 < N_t ∧
          ∀ x, ‖fderiv ℝ (u t) x‖ ≤ C * (‖omega t x‖ + N_t) := by
  intro h
  obtain ⟨C, hC, hN⟩ := h (fun _ => harmonicField) (fun _ x => curl_3d harmonicField x)
    (fun _ _ => rfl) (fun _ => harmonicField_incompressible)
  obtain ⟨N, hN_pos, hbound⟩ := hN 0
  have hx := hbound (EuclideanSpace.single 0 (C * N))
  have hlow := norm_fderiv_harmonicField (EuclideanSpace.single 0 (C * N))
  simp only [curl_harmonicField, norm_zero, zero_add] at hx
  simp only [Fin.isValue, PiLp.single_eq_same, abs_mul] at hlow
  rw [abs_of_pos hC, abs_of_pos hN_pos] at hlow
  linarith [mul_pos hC hN_pos]

-- 4. THE CONDITIONAL GRADIENT BOUND

/-- Pointwise Biot-Savart control on [0, T], with constants uniform in time.
    This is an assumption about one particular solution: by
    `not_biot_savart_pointwise_bound` it does not hold for every divergence-free field. -/
def BiotSavartControl (u omega : ℝ → g → g) (T : ℝ) : Prop :=
  ∃ C N : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (u t) x‖ ≤ C * (‖omega t x‖ + N)

/-- If the vorticity is uniformly bounded on [0, T] and the solution satisfies a
    uniform pointwise Biot-Savart control, then the velocity gradient is uniformly
    bounded on [0, T]. -/
theorem velocity_gradient_bound_of_vorticity_bound
    (u omega : ℝ → g → g) (T : ℝ)
    (h_BS : BiotSavartControl u omega T)
    (h_vort_bound : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖omega t x‖ ≤ M) :
    ∃ C_grad : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (u t) x‖ ≤ C_grad := by
  obtain ⟨C, N, hC, hBS⟩ := h_BS
  obtain ⟨M, hM⟩ := h_vort_bound
  refine ⟨C * (M + N), fun t ht x => (hBS t ht x).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (add_le_add_left (hM t ht x) N) hC

/-- Refusal of `BiotSavartControl` as a hypothesis: it follows from a uniform gradient
    bound with `C = 1` and `N = G`, which is the conclusion it is used to derive. -/
theorem biotSavartControl_of_gradient_bound (u omega : ℝ → g → g) (T : ℝ)
    (h : ∃ G : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (u t) x‖ ≤ G) :
    BiotSavartControl u omega T := by
  obtain ⟨G, hG⟩ := h
  exact ⟨1, G, zero_le_one, fun t ht x => by linarith [hG t ht x, norm_nonneg (omega t x)]⟩

/-- Under a vorticity bound, `BiotSavartControl` is equivalent to the gradient bound itself,
    so `velocity_gradient_bound_of_vorticity_bound` assumes what it concludes. -/
theorem biotSavartControl_iff_gradient_bound (u omega : ℝ → g → g) (T : ℝ)
    (h_vort_bound : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖omega t x‖ ≤ M) :
    BiotSavartControl u omega T ↔ ∃ G : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (u t) x‖ ≤ G :=
  ⟨fun h => velocity_gradient_bound_of_vorticity_bound u omega T h h_vort_bound,
    biotSavartControl_of_gradient_bound u omega T⟩
