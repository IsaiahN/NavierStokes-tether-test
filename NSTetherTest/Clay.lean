/-
Copyright (c) 2026 Isaiah Nwukor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Isaiah Nwukor
-/
import NSTetherTest.StructureNavierStokes
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The Clay Millennium Problem, Statement (A)

Statement (A) of the Clay problem, written down as a Lean proposition.

This fixes the target before any further search: the theorems in `NSTetherTest.lean`
are conditional statements about a solution assumed to exist for all time, and they
can be compared against this statement rather than against a paraphrase of it.

Statement (A) is also split by genericity, in two independent senses: for an open dense
set of data, and for almost every datum under a probability measure. Neither of these
implies the other in infinite dimensions, and (A) implies both.

Reference: C. Fefferman, "Existence and smoothness of the Navier-Stokes equation",
Clay Mathematics Institute official problem description (2000), statement (A).
-/

open Real Set MeasureTheory SchwartzMap
open scoped ContDiff

/-- Fefferman's condition (4): every derivative of `u₀` decays faster than any power. -/
def RapidlyDecaying (u₀ : g → g) : Prop :=
  ∀ (n : ℕ) (K : ℝ), ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ n u₀ x‖ ≤ C * (1 + ‖x‖) ^ (-K)

/-- The conclusion of statement (A) for one initial datum: smooth `u` and `p` on
    ℝ³ × [0, ∞) solving the unforced Navier-Stokes equations with bounded energy.

    The momentum equation is imposed for t > 0, where `deriv` is the two-sided time
    derivative of a function smooth near t. At t = 0 it follows by continuity from
    smoothness up to the boundary. -/
def HasGlobalSmoothSolution (nu : ℝ) (u₀ : g → g) : Prop :=
  ∃ (u : ℝ → g → g) (p : ℝ → g → ℝ),
    ContDiffOn ℝ ∞ (fun z : ℝ × g => u z.1 z.2) (Ici 0 ×ˢ univ) ∧
    ContDiffOn ℝ ∞ (fun z : ℝ × g => p z.1 z.2) (Ici 0 ×ˢ univ) ∧
    (∀ t, 0 ≤ t → IsIncompressible (u t)) ∧
    (∀ t, 0 < t → ∀ x, deriv (fun s => u s x) t + advection (u t) (u t) x =
        -gradScalar (p t) x + nu • laplacianVec (u t) x) ∧
    (∀ x, u 0 x = u₀ x) ∧
    ∃ E : ℝ, ∀ t, 0 ≤ t → Integrable (fun x => ‖u t x‖ ^ 2) ∧ ∫ x, ‖u t x‖ ^ 2 ≤ E

/-- Statement (A) of the Clay problem: for ν > 0 and smooth, divergence-free, rapidly
    decaying initial data, with zero forcing, a global smooth solution with bounded
    energy exists. -/
def ClayStatementA : Prop :=
  ∀ (nu : ℝ), 0 < nu → ∀ u₀ : g → g,
    ContDiff ℝ ∞ u₀ → IsIncompressible u₀ → RapidlyDecaying u₀ →
    HasGlobalSmoothSolution nu u₀

/-- A check of the definition against a known case: zero data has the zero solution.
    It rules out that `HasGlobalSmoothSolution` is unsatisfiable by a typo. -/
theorem hasGlobalSmoothSolution_zero (nu : ℝ) : HasGlobalSmoothSolution nu 0 := by
  refine ⟨fun _ _ => 0, fun _ _ => 0, contDiffOn_const, contDiffOn_const, ?_, ?_, fun _ => rfl,
    0, fun _ _ => ?_⟩
  · intro t _ x
    simp [div_3d, partial_deriv]
  · intro t _ x
    have hg : gradScalar (fun _ : g => (0 : ℝ)) x = 0 := by
      ext i
      fin_cases i <;> simp [gradScalar]
    simp [advection, laplacianVec, hg]
  · simp

-- ============================================================
-- Genericity: two independent senses
-- ============================================================

/-- Divergence-free Schwartz vector fields. Schwartz fields are smooth and satisfy
    Fefferman's condition (4) (`rapidlyDecaying_of_schwartz`), so this is a space of
    admissible initial data, with the Schwartz topology. -/
def DivFreeData : Type := {u₀ : 𝓢(g, g) // IsIncompressible u₀}

noncomputable instance : TopologicalSpace DivFreeData := instTopologicalSpaceSubtype

noncomputable instance : MeasurableSpace DivFreeData := borel DivFreeData

instance : BorelSpace DivFreeData := ⟨rfl⟩

/-- (A₁), topological sense: global smooth solutions exist for an open dense set of data. -/
def ClayGenericTopological : Prop :=
  ∀ nu : ℝ, 0 < nu → ∃ S : Set DivFreeData, IsOpen S ∧ Dense S ∧
    ∀ u₀ ∈ S, HasGlobalSmoothSolution nu (u₀.1 : g → g)

/-- (A₁), probabilistic sense: global smooth solutions exist for almost every datum drawn
    from `μ`. The measure is a parameter: which distribution of initial data is natural
    is a separate choice, and it is recorded here rather than fixed silently. -/
def ClayGenericMeasure (μ : Measure DivFreeData) : Prop :=
  ∀ nu : ℝ, 0 < nu → ∀ᵐ u₀ ∂μ, HasGlobalSmoothSolution nu (u₀.1 : g → g)

/-- Schwartz fields satisfy Fefferman's decay condition (4). -/
theorem rapidlyDecaying_of_schwartz (f : 𝓢(g, g)) : RapidlyDecaying f := by
  intro n K
  set k : ℕ := ⌈K⌉₊
  set C := 2 ^ k * (Finset.Iic (k, n)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
  refine ⟨C, fun x => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
  have hpos : 0 < (1 + ‖x‖) ^ k := by positivity
  have hb := f.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n)) le_rfl le_rfl x
  have hC : 0 ≤ C := mul_nonneg (by positivity) (apply_nonneg _ _)
  have hkK : (1 + ‖x‖) ^ K ≤ (1 + ‖x‖) ^ k := by
    rw [← Real.rpow_natCast]
    by_cases hK : 0 ≤ K
    · exact Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil K)
    · exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [Nat.cast_nonneg (α := ℝ) k])
  calc ‖iteratedFDeriv ℝ n f x‖ ≤ C / (1 + ‖x‖) ^ k := by
        rw [le_div_iff₀ hpos, mul_comm]
        exact hb
    _ ≤ C / (1 + ‖x‖) ^ K :=
        div_le_div_of_nonneg_left hC (Real.rpow_pos_of_pos (by linarith) K) hkK
    _ = C * (1 + ‖x‖) ^ (-K) := by
        rw [Real.rpow_neg (by linarith), div_eq_mul_inv]

/-- (A) implies the topological generic statement. -/
theorem clayGenericTopological_of_clayStatementA (h : ClayStatementA) :
    ClayGenericTopological :=
  fun nu hnu => ⟨univ, isOpen_univ, dense_univ, fun u₀ _ =>
    h nu hnu _ u₀.1.smooth' u₀.2 (rapidlyDecaying_of_schwartz u₀.1)⟩

/-- (A) implies the probabilistic generic statement, for every measure. -/
theorem clayGenericMeasure_of_clayStatementA (h : ClayStatementA) (μ : Measure DivFreeData) :
    ClayGenericMeasure μ :=
  fun nu hnu => Filter.Eventually.of_forall fun u₀ =>
    h nu hnu _ u₀.1.smooth' u₀.2 (rapidlyDecaying_of_schwartz u₀.1)

/-- The data with a global smooth solution, for viscosity `nu`. -/
def goodData (nu : ℝ) : Set DivFreeData :=
  {u₀ | HasGlobalSmoothSolution nu (u₀.1 : g → g)}

/-- Under openness of the good data, the topological generic statement holds exactly when the
    blow-up data contain no open set, i.e. no blow-up is stable under small perturbations.

    The hypothesis `hopen` is assumed, not proved here. It is expected to follow from known
    results: stability of global solutions in critical spaces (Gallagher-Iftimie-Planchon 2003,
    Auscher-Dubois-Tchamitchian 2004), since convergence in the Schwartz topology implies
    convergence in those spaces, together with persistence of regularity for Schwartz data. -/
theorem clayGenericTopological_iff_no_stable_blowup
    (hopen : ∀ nu : ℝ, 0 < nu → IsOpen (goodData nu)) :
    ClayGenericTopological ↔ ∀ nu : ℝ, 0 < nu → interior (goodData nu)ᶜ = ∅ := by
  constructor
  · intro h nu hnu
    obtain ⟨S, -, hS, hSg⟩ := h nu hnu
    rw [interior_eq_empty_iff_dense_compl, compl_compl]
    exact Dense.mono (fun u₀ hu => hSg u₀ hu) hS
  · intro h nu hnu
    have hd := h nu hnu
    rw [interior_eq_empty_iff_dense_compl, compl_compl] at hd
    exact ⟨goodData nu, hopen nu hnu, hd, fun u₀ hu => hu⟩
