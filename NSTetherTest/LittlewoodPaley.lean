/-
Copyright (c) 2026 Isaiah Nwukor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Isaiah Nwukor
-/
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Data.Int.Log

/-!
# Littlewood-Paley Theory and Besov Spaces

This file defines the LP projectors and the critical Besov norm from
Mathlib primitives, and proves the L² Littlewood-Paley estimates, Bernstein's
inequality for all exponents 1 ≤ p ≤ q, and the embedding H¹ ⊂ B^0_{3,1} for
Schwartz functions, and the square function estimate for p = 2. The
general-exponent square function estimate is stated with `sorry` and annotated
with the standard references.

References:
- Grafakos, "Classical Fourier Analysis", 3rd ed., Springer 2014.
  (Littlewood-Paley theory: Ch. 6; Bernstein: Ch. 6; Square function: Ch. 6)
- Bahouri, Chemin, Danchin, "Fourier Analysis and Nonlinear Partial
  Differential Equations", Springer 2011. (LP theory: Ch. 2;
  Bernstein: Prop. 2.1; Square function: Thm. 2.3)
- Tao, "247B Notes 1-2" (2016), Theorem 8.4 (Square function),
  Theorem 8.5 (Bernstein).
-/

open Real MeasureTheory FourierTransform SchwartzMap LineDeriv
open scoped ContDiff InnerProductSpace

/-- Euclidean 3-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

-- ============================================================
-- 1. THE DYADIC BUMP
-- ============================================================

/-- A smooth radial cutoff χ with χ = 1 on |ξ| ≤ 1 and χ = 0 on |ξ| ≥ 2. -/
noncomputable def lpCutoff : ContDiffBump (0 : ℝ³) :=
  ⟨1, 2, one_pos, one_lt_two⟩

/-- The dyadic bump φ(ξ) = χ(ξ/2) - χ(ξ), supported in the annulus 1 ≤ |ξ| ≤ 4.
    (The standard construction, e.g. Bahouri-Chemin-Danchin, Ch. 2.) -/
noncomputable def dyadicBump : ℝ³ → ℂ :=
  fun ξ => ((lpCutoff ((2 : ℝ)⁻¹ • ξ) - lpCutoff ξ : ℝ) : ℂ)

/-- φ vanishes on the inner ball |ξ| ≤ 1. -/
theorem dyadicBump_eq_zero_of_norm_le_one {ξ : ℝ³} (hξ : ‖ξ‖ ≤ 1) : dyadicBump ξ = 0 := by
  have h1 : lpCutoff ξ = 1 := lpCutoff.one_of_mem_closedBall (by simpa [lpCutoff] using hξ)
  have h2 : lpCutoff ((2 : ℝ)⁻¹ • ξ) = 1 := by
    refine lpCutoff.one_of_mem_closedBall ?_
    simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, lpCutoff]
    norm_num
    linarith
  simp [dyadicBump, h1, h2]

/-- φ vanishes outside the ball |ξ| < 4. -/
theorem dyadicBump_eq_zero_of_four_le_norm {ξ : ℝ³} (hξ : 4 ≤ ‖ξ‖) : dyadicBump ξ = 0 := by
  have h1 : lpCutoff ξ = 0 := lpCutoff.zero_of_le_dist (by simp [lpCutoff]; linarith)
  have h2 : lpCutoff ((2 : ℝ)⁻¹ • ξ) = 0 := by
    refine lpCutoff.zero_of_le_dist ?_
    simp only [dist_zero_right, norm_smul, lpCutoff]
    norm_num
    linarith
  simp [dyadicBump, h1, h2]

/-- The dyadic scaling: φ_j(ξ) = φ(2^{-j} ξ). -/
noncomputable def dyadicBumpScaled (j : ℤ) : ℝ³ → ℂ :=
  fun ξ => dyadicBump (((2 : ℝ) ^ (-j)) • ξ)

lemma norm_dyadicBump_le_one (ξ : ℝ³) : ‖dyadicBump ξ‖ ≤ 1 := by
  simp only [dyadicBump, Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [lpCutoff.nonneg' ξ, lpCutoff.le_one (x := ξ),
    lpCutoff.nonneg' ((2 : ℝ)⁻¹ • ξ), lpCutoff.le_one (x := (2 : ℝ)⁻¹ • ξ)]

lemma norm_dyadicBumpScaled_le_one (j : ℤ) (ξ : ℝ³) : ‖dyadicBumpScaled j ξ‖ ≤ 1 :=
  norm_dyadicBump_le_one _

lemma norm_zpow_smul (j : ℤ) (ξ : ℝ³) : ‖((2 : ℝ) ^ (-j)) • ξ‖ = (2 : ℝ) ^ (-j) * ‖ξ‖ := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- φ_j vanishes outside the ball of radius 4·2^j. -/
lemma dyadicBumpScaled_eq_zero_of_le (j : ℤ) {ξ : ℝ³} (hξ : 4 * (2 : ℝ) ^ j ≤ ‖ξ‖) :
    dyadicBumpScaled j ξ = 0 := by
  apply dyadicBump_eq_zero_of_four_le_norm
  rw [norm_zpow_smul, zpow_neg, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hξ

/-- φ_j vanishes on the ball of radius 2^j. -/
lemma dyadicBumpScaled_eq_zero_of_le' (j : ℤ) {ξ : ℝ³} (hξ : ‖ξ‖ ≤ (2 : ℝ) ^ j) :
    dyadicBumpScaled j ξ = 0 := by
  apply dyadicBump_eq_zero_of_norm_le_one
  rw [norm_zpow_smul, zpow_neg, ← div_eq_inv_mul, div_le_iff₀ (by positivity), one_mul]
  exact hξ

lemma contDiff_dyadicBumpScaled (j : ℤ) : ContDiff ℝ ∞ (dyadicBumpScaled j) := by
  have hχ : ContDiff ℝ ∞ (fun ξ : ℝ³ => lpCutoff ξ) := lpCutoff.contDiff
  have h1 := hχ.comp ((contDiff_const_smul ((2 : ℝ)⁻¹)).comp (contDiff_const_smul ((2 : ℝ) ^ (-j))))
  have h2 := hχ.comp (contDiff_const_smul ((2 : ℝ) ^ (-j)) (F := ℝ³))
  exact Complex.ofRealCLM.contDiff.comp (h1.sub h2)

lemma hasCompactSupport_dyadicBumpScaled (j : ℤ) : HasCompactSupport (dyadicBumpScaled j) :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℝ³) (4 * (2 : ℝ) ^ j)) fun ξ hξ => by
    apply dyadicBumpScaled_eq_zero_of_le
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
    exact hξ.le

lemma hasTemperateGrowth_dyadicBumpScaled (j : ℤ) : (dyadicBumpScaled j).HasTemperateGrowth :=
  (hasCompactSupport_dyadicBumpScaled j).hasTemperateGrowth (contDiff_dyadicBumpScaled j)

-- ============================================================
-- 2. THE LITTLEWOOD-PALEY PROJECTORS
-- ============================================================

/-- The LP projector: Δ_j u = F^{-1}(φ_j · F u). -/
noncomputable def LP (j : ℤ) (u : ℝ³ → ℂ) : ℝ³ → ℂ :=
  𝓕⁻ (fun ξ => dyadicBumpScaled j ξ * 𝓕 u ξ)

lemma integrable_norm_sq_of_schwartz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : 𝓢(ℝ³, F)) : Integrable (fun x => ‖f x‖ ^ 2) :=
  (f.memLp ((2 : ℕ) : ENNReal)).integrable_norm_pow two_ne_zero

/-- Δ_j as a map on Schwartz space. -/
noncomputable def LPs (j : ℤ) (u : 𝓢(ℝ³, ℂ)) : 𝓢(ℝ³, ℂ) :=
  fourierMultiplierCLM ℂ (dyadicBumpScaled j) u

lemma coe_LPs (j : ℤ) (u : 𝓢(ℝ³, ℂ)) : (LPs j u : ℝ³ → ℂ) = LP j u := by
  rw [LPs, fourierMultiplierCLM_apply, fourierInv_coe,
    smulLeftCLM_apply (hasTemperateGrowth_dyadicBumpScaled j), LP, fourier_coe]
  rfl

lemma fourier_LPs_apply (j : ℤ) (u : 𝓢(ℝ³, ℂ)) (ξ : ℝ³) :
    𝓕 (LPs j u) ξ = dyadicBumpScaled j ξ * 𝓕 (u : ℝ³ → ℂ) ξ := by
  rw [LPs, fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    smulLeftCLM_apply_apply (hasTemperateGrowth_dyadicBumpScaled j), smul_eq_mul, fourier_coe]

-- ============================================================
-- 3. THE BESOV NORM
-- ============================================================

/-- The critical Besov norm: ||u||_{B^0_{3,1}} = Σ_j ||Δ_j u||_{L^3}. -/
noncomputable def BesovNorm (u : ℝ³ → ℂ) : ℝ :=
  ∑' j : ℤ, (∫ x, ‖LP j u x‖ ^ 3) ^ (1 / 3 : ℝ)

-- ============================================================
-- 4. L² ESTIMATES (PLANCHEREL)
-- ============================================================

/-- Plancherel for Δ_j u. -/
lemma integral_norm_sq_LP (j : ℤ) (u : 𝓢(ℝ³, ℂ)) :
    ∫ x, ‖LP j u x‖ ^ 2 = ∫ ξ, ‖dyadicBumpScaled j ξ * 𝓕 (u : ℝ³ → ℂ) ξ‖ ^ 2 := by
  rw [← coe_LPs, ← integral_norm_sq_fourier (LPs j u)]
  simp_rw [fourier_LPs_apply]

/-- ||Δ_j u||_{L²} ≤ ||u||_{L²}. -/
lemma integral_norm_sq_LP_le (j : ℤ) (u : 𝓢(ℝ³, ℂ)) :
    ∫ x, ‖LP j u x‖ ^ 2 ≤ ∫ x, ‖u x‖ ^ 2 := by
  rw [integral_norm_sq_LP, ← integral_norm_sq_fourier u]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
    (integrable_norm_sq_of_schwartz (𝓕 u)) (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [norm_mul, mul_pow, fourier_coe]
  exact mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (norm_nonneg _) (norm_dyadicBumpScaled_le_one j ξ))

lemma norm_fourier_lineDerivOp (u : 𝓢(ℝ³, ℂ)) (k : Fin 3) (ξ : ℝ³) :
    ‖𝓕 (∂_{EuclideanSpace.single k (1 : ℝ)} u) ξ‖ = 2 * π * ‖ξ k‖ * ‖𝓕 (u : ℝ³ → ℂ) ξ‖ := by
  have ht : (inner ℝ · (EuclideanSpace.single k (1 : ℝ)) : ℝ³ → ℝ).HasTemperateGrowth :=
    ((innerSL ℝ).flip _).hasTemperateGrowth
  rw [fourier_lineDerivOp_eq, smul_apply, smulLeftCLM_apply_apply ht,
    EuclideanSpace.inner_single_right, fourier_coe]
  simp [abs_of_pos pi_pos]
  ring

/-- 4^j ||Δ_j u||²_{L²} ≤ ||∇u||²_{L²}. -/
lemma sq_zpow_mul_integral_norm_sq_LP_le (j : ℤ) (u : 𝓢(ℝ³, ℂ)) :
    ((2 : ℝ) ^ j) ^ 2 * ∫ x, ‖LP j u x‖ ^ 2 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
  set D : Fin 3 → 𝓢(ℝ³, ℂ) := fun k => ∂_{EuclideanSpace.single k (1 : ℝ)} u
  have hpt : ∀ ξ, ((2 : ℝ) ^ j) ^ 2 * ‖dyadicBumpScaled j ξ * 𝓕 (u : ℝ³ → ℂ) ξ‖ ^ 2 ≤
      ((2 * π)⁻¹) ^ 2 * ∑ k, ‖𝓕 (D k) ξ‖ ^ 2 := by
    intro ξ
    have hsum : ((2 * π)⁻¹) ^ 2 * ∑ k, ‖𝓕 (D k) ξ‖ ^ 2 = ‖ξ‖ ^ 2 * ‖𝓕 (u : ℝ³ → ℂ) ξ‖ ^ 2 := by
      simp only [D, norm_fourier_lineDerivOp, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      field_simp
    rw [hsum, norm_mul, mul_pow, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    by_cases h0 : dyadicBumpScaled j ξ = 0
    · simp [h0]
    · have hξ : (2 : ℝ) ^ j < ‖ξ‖ :=
        lt_of_not_ge fun h => h0 (dyadicBumpScaled_eq_zero_of_le' j h)
      calc ((2 : ℝ) ^ j) ^ 2 * ‖dyadicBumpScaled j ξ‖ ^ 2 ≤ ((2 : ℝ) ^ j) ^ 2 * 1 := by
            gcongr
            exact pow_le_one₀ (norm_nonneg _) (norm_dyadicBumpScaled_le_one j ξ)
        _ ≤ ‖ξ‖ ^ 2 := by
            rw [mul_one]
            exact pow_le_pow_left₀ (by positivity) hξ.le 2
  have hint : Integrable (fun ξ => ((2 * π)⁻¹) ^ 2 * ∑ k, ‖𝓕 (D k) ξ‖ ^ 2) :=
    (integrable_finsetSum _ fun k _ => integrable_norm_sq_of_schwartz (𝓕 (D k))).const_mul _
  rw [integral_norm_sq_LP, ← integral_const_mul]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) hint
    (Filter.Eventually.of_forall hpt)).trans ?_
  rw [integral_const_mul, integral_finsetSum _ fun k _ => integrable_norm_sq_of_schwartz _]
  simp_rw [integral_norm_sq_fourier]
  have hDu : Integrable (fun x => ‖fderiv ℝ u x‖ ^ 2) := by
    simpa [fderivCLM_apply] using integrable_norm_sq_of_schwartz (fderivCLM ℝ ℝ³ ℂ u)
  have hDk : ∀ k, ∫ x, ‖D k x‖ ^ 2 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
    intro k
    refine integral_mono (integrable_norm_sq_of_schwartz _) hDu fun x => ?_
    have := (fderiv ℝ u x).le_opNorm (EuclideanSpace.single k 1)
    simp only [PiLp.norm_single, norm_one, mul_one] at this
    simp only [D, lineDerivOp_apply_eq_fderiv]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hI : 0 ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := integral_nonneg fun _ => by positivity
  have hc : ((2 * π)⁻¹) ^ 2 * 3 ≤ 1 := by
    rw [inv_pow, ← div_eq_inv_mul, div_le_one (by positivity)]
    nlinarith [two_le_pi]
  calc ((2 * π)⁻¹) ^ 2 * ∑ k, ∫ x, ‖D k x‖ ^ 2
      ≤ ((2 * π)⁻¹) ^ 2 * ∑ _k : Fin 3, ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hDk k) (by positivity)
    _ ≤ ∫ x, ‖fderiv ℝ u x‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        nlinarith

-- ============================================================
-- 5. THE BERNSTEIN INEQUALITY
-- ============================================================

/-- ‖Δ_j u (x)‖ ≤ ∫ |φ_j 𝓕u|. -/
lemma norm_LP_le (j : ℤ) (u : ℝ³ → ℂ) (x : ℝ³) :
    ‖LP j u x‖ ≤ ∫ ξ, ‖dyadicBumpScaled j ξ * 𝓕 u ξ‖ := by
  rw [LP, Real.fourierInv_eq]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp_rw [Circle.norm_smul]

/-- The volume of the unit ball in ℝ³. -/
noncomputable def unitBallVolume : ℝ := volume.real (Metric.ball (0 : ℝ³) 1)

lemma unitBallVolume_nonneg : 0 ≤ unitBallVolume := measureReal_nonneg

lemma volume_real_ball (R : ℝ) (hR : 0 ≤ R) :
    volume.real (Metric.ball (0 : ℝ³) R) = R ^ 3 * unitBallVolume := by
  simp only [Measure.real, Measure.addHaar_ball volume (0 : ℝ³) hR, finrank_euclideanSpace_fin,
    unitBallVolume]
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Cauchy-Schwarz on the support of φ_j: ∫ |φ_j 𝓕u| ≤ |B(0, 4·2^j)|^{1/2} ||Δ_j u||_{L²}. -/
lemma integral_norm_le_sqrt (j : ℤ) (u : 𝓢(ℝ³, ℂ)) :
    ∫ ξ, ‖dyadicBumpScaled j ξ * 𝓕 (u : ℝ³ → ℂ) ξ‖ ≤
      Real.sqrt ((4 * (2 : ℝ) ^ j) ^ 3 * unitBallVolume) * Real.sqrt (∫ x, ‖LP j u x‖ ^ 2) := by
  set B := Metric.ball (0 : ℝ³) (4 * (2 : ℝ) ^ j)
  set g : ℝ³ → ℝ := fun ξ => ‖𝓕 (LPs j u) ξ‖
  have hg : ∀ ξ, ‖dyadicBumpScaled j ξ * 𝓕 (u : ℝ³ → ℂ) ξ‖ = B.indicator 1 ξ * g ξ := by
    intro ξ
    simp only [g, fourier_LPs_apply]
    by_cases hξ : ξ ∈ B
    · simp [hξ]
    · simp only [Set.indicator_of_notMem hξ, zero_mul]
      simp only [B, Metric.mem_ball, dist_zero_right, not_lt] at hξ
      simp [dyadicBumpScaled_eq_zero_of_le j hξ]
  have hB : MeasurableSet B := measurableSet_ball
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun ξ => Set.indicator_nonneg (fun _ _ => zero_le_one) ξ)
    (Filter.Eventually.of_forall fun ξ => norm_nonneg (𝓕 (LPs j u) ξ))
    (memLp_indicator_const (ENNReal.ofReal 2) hB.nullMeasurableSet (1 : ℝ)
      (Or.inr measure_ball_lt_top.ne))
    ((𝓕 (LPs j u)).memLp (ENNReal.ofReal 2)).norm
  have h1 : ∫ ξ, (B.indicator (fun _ => (1 : ℝ)) ξ) ^ (2 : ℝ) =
      (4 * (2 : ℝ) ^ j) ^ 3 * unitBallVolume := by
    have hind : ∀ ξ, (B.indicator (fun _ => (1 : ℝ)) ξ) ^ (2 : ℝ) = B.indicator 1 ξ := by
      intro ξ
      by_cases hξ : ξ ∈ B <;> simp [hξ]
    simp_rw [hind]
    rw [integral_indicator_one hB, volume_real_ball _ (by positivity)]
  have h2 : ∫ ξ, ‖𝓕 (LPs j u) ξ‖ ^ (2 : ℝ) = ∫ x, ‖LP j u x‖ ^ 2 := by
    simp_rw [Real.rpow_two]
    rw [integral_norm_sq_fourier, coe_LPs]
  rw [h1, h2] at h
  simp_rw [hg, Real.sqrt_eq_rpow]
  exact h

lemma sq_sqrt_two_zpow (j : ℤ) : (Real.sqrt 2 ^ j) ^ 2 = (2 : ℝ) ^ j := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, Real.sq_sqrt (by norm_num)]

/-- Bernstein, L² → L∞: ‖Δ_j u‖_∞ ≤ 8 |B(0,1)|^{1/2} 2^{3j/2} ||Δ_j u||_{L²}. -/
lemma norm_LP_le_sqrt (j : ℤ) (u : 𝓢(ℝ³, ℂ)) (x : ℝ³) :
    ‖LP j u x‖ ≤
      8 * Real.sqrt unitBallVolume * (Real.sqrt 2 ^ j) ^ 3 * Real.sqrt (∫ x, ‖LP j u x‖ ^ 2) := by
  refine (norm_LP_le j u x).trans ((integral_norm_le_sqrt j u).trans (le_of_eq ?_))
  congr 1
  rw [show (4 * (2 : ℝ) ^ j) ^ 3 * unitBallVolume =
      (8 * Real.sqrt unitBallVolume * (Real.sqrt 2 ^ j) ^ 3) ^ 2 by
    have e1 := sq_sqrt_two_zpow j
    have e2 := Real.sq_sqrt unitBallVolume_nonneg
    calc (4 * (2 : ℝ) ^ j) ^ 3 * unitBallVolume
        = 64 * ((Real.sqrt 2 ^ j) ^ 2) ^ 3 * Real.sqrt unitBallVolume ^ 2 := by rw [e1, e2]; ring
      _ = _ := by ring]
  exact Real.sqrt_sq (by positivity)

/-- The constant in Bernstein's inequality from L² to L³. -/
noncomputable def bernsteinConst : ℝ := (8 * Real.sqrt unitBallVolume) ^ (1 / 3 : ℝ)

lemma bernsteinConst_nonneg : 0 ≤ bernsteinConst := Real.rpow_nonneg (by positivity) _

lemma bernsteinConst_pow_three : bernsteinConst ^ 3 = 8 * Real.sqrt unitBallVolume := by
  rw [bernsteinConst, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

/-- Bernstein, L² → L³: ||Δ_j u||_{L³} ≤ c 2^{j/2} ||Δ_j u||_{L²}. -/
theorem bernstein_two_three (j : ℤ) (u : 𝓢(ℝ³, ℂ)) :
    (∫ x, ‖LP j u x‖ ^ 3) ^ (1 / 3 : ℝ) ≤
      bernsteinConst * Real.sqrt 2 ^ j * Real.sqrt (∫ x, ‖LP j u x‖ ^ 2) := by
  set a := ∫ x, ‖LP j u x‖ ^ 2
  set M := 8 * Real.sqrt unitBallVolume * (Real.sqrt 2 ^ j) ^ 3 * Real.sqrt a
  have ha : 0 ≤ a := integral_nonneg fun _ => by positivity
  have hint : Integrable (fun x => ‖LP j u x‖ ^ 2) := by
    rw [← coe_LPs]
    exact integrable_norm_sq_of_schwartz _
  have h3 : ∫ x, ‖LP j u x‖ ^ 3 ≤ M * a := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
      (hint.const_mul M) (Filter.Eventually.of_forall fun x => ?_)
    have e : ‖LP j u x‖ ^ 3 = ‖LP j u x‖ * ‖LP j u x‖ ^ 2 := by ring
    simp only [e]
    exact mul_le_mul_of_nonneg_right (norm_LP_le_sqrt j u x) (by positivity)
  set Y := bernsteinConst * Real.sqrt 2 ^ j * Real.sqrt a
  have hY0 : 0 ≤ Y := mul_nonneg (mul_nonneg bernsteinConst_nonneg (by positivity)) (by positivity)
  have hY : M * a = Y ^ 3 := by
    simp only [M, Y, mul_pow, bernsteinConst_pow_three]
    rw [pow_succ (Real.sqrt a), Real.sq_sqrt ha]
    ring
  calc (∫ x, ‖LP j u x‖ ^ 3) ^ (1 / 3 : ℝ)
      ≤ (Y ^ 3) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) (h3.trans hY.le) (by norm_num)
    _ = Y := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hY0]
        norm_num

-- ------------------------------------------------------------
-- 5b. General exponents: the reproducing kernel
-- ------------------------------------------------------------

/-- A wider cutoff, equal to 1 on |ξ| ≤ 4, so that it is 1 on the support of φ. -/
noncomputable def wideCutoff : ContDiffBump (0 : ℝ³) :=
  ⟨4, 8, by norm_num, by norm_num⟩

noncomputable def wideBump : ℝ³ → ℂ := fun ξ => ((wideCutoff ξ : ℝ) : ℂ)

lemma contDiff_wideBump : ContDiff ℝ ∞ wideBump :=
  Complex.ofRealCLM.contDiff.comp wideCutoff.contDiff

lemma hasCompactSupport_wideBump : HasCompactSupport wideBump :=
  wideCutoff.hasCompactSupport.comp_left Complex.ofReal_zero

lemma wideBump_eq_one {ξ : ℝ³} (hξ : ‖ξ‖ ≤ 4) : wideBump ξ = 1 := by
  simp only [wideBump]
  rw [wideCutoff.one_of_mem_closedBall (by simpa [wideCutoff] using hξ)]
  simp

/-- ψ as a Schwartz function. -/
noncomputable def wideBumpS : 𝓢(ℝ³, ℂ) :=
  hasCompactSupport_wideBump.toSchwartzMap contDiff_wideBump

/-- The reproducing kernel K = 𝓕⁻ ψ. -/
noncomputable def lpKernel : 𝓢(ℝ³, ℂ) := 𝓕⁻ wideBumpS

lemma fourier_lpKernel : 𝓕 (lpKernel : ℝ³ → ℂ) = wideBump := by
  rw [← fourier_coe, lpKernel, FourierTransform.fourier_fourierInv_eq]
  rfl

/-- The dilated kernel K_L(z) = L³ K(L z), whose Fourier transform is ψ(ξ / L). -/
noncomputable def scaledKernel (L : ℝ) (z : ℝ³) : ℂ := ((L ^ 3 : ℝ) : ℂ) * lpKernel (L • z)

lemma fourier_scaledKernel {L : ℝ} (hL : 0 < L) (ξ : ℝ³) :
    ∫ z, 𝐞 (-⟪z, ξ⟫_ℝ) • scaledKernel L z = wideBump (L⁻¹ • ξ) := by
  have h := Measure.integral_comp_smul (μ := volume)
    (fun w : ℝ³ => 𝐞 (-⟪w, L⁻¹ • ξ⟫_ℝ) • lpKernel w) L
  have e : ∀ z : ℝ³, 𝐞 (-⟪z, ξ⟫_ℝ) • scaledKernel L z =
      ((L ^ 3 : ℝ) : ℂ) * (𝐞 (-⟪L • z, L⁻¹ • ξ⟫_ℝ) • lpKernel (L • z)) := by
    intro z
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hL.ne',
      one_mul, scaledKernel, Circle.smul_def, Circle.smul_def]
    ring
  simp_rw [e]
  rw [integral_const_mul, h, ← fourier_eq, fourier_lpKernel, finrank_euclideanSpace_fin,
    abs_of_pos (by positivity), Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity), Complex.ofReal_one, one_mul]

lemma integrable_scaledKernel {L : ℝ} (hL : 0 < L) : Integrable (scaledKernel L) :=
  (lpKernel.integrable.comp_smul hL.ne').const_mul _

lemma continuous_scaledKernel (L : ℝ) : Continuous (scaledKernel L) :=
  continuous_const.mul (lpKernel.continuous.comp (continuous_const_smul L))

lemma continuous_fourierInv_of_integrable {g : ℝ³ → ℂ} (hg : Integrable g) :
    Continuous (𝓕⁻ g) := by
  have : 𝓕⁻ g = fun w => 𝓕 g (-w) := funext fun w => fourierInv_eq_fourier_neg g w
  rw [this]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ hg).comp continuous_neg

/-- The reproducing formula: if ψ(ξ/L) = 1 on the support of g, then
    𝓕⁻ g = K_L * 𝓕⁻ g. -/
lemma fourierInv_eq_conv {L : ℝ} (hL : 0 < L) {g : ℝ³ → ℂ} (hg : Integrable g)
    (hsupp : ∀ ξ, g ξ ≠ 0 → wideBump (L⁻¹ • ξ) = 1) (x : ℝ³) :
    𝓕⁻ g x = ∫ y, scaledKernel L (x - y) * 𝓕⁻ g y := by
  set K := scaledKernel L
  have hK := integrable_scaledKernel hL
  -- Fubini
  have hint : Integrable (Function.uncurry fun (y : ℝ³) (ξ : ℝ³) =>
      K (x - y) * (𝐞 ⟪ξ, y⟫_ℝ • g ξ)) (volume.prod volume) := by
    refine Integrable.mono' ((hK.comp_sub_left x).norm.mul_prod hg.norm) ?_ ?_
    · refine AEStronglyMeasurable.mul ?_ ?_
      · exact ((continuous_scaledKernel L).comp
          (continuous_const.sub continuous_fst)).aestronglyMeasurable
      · refine AEStronglyMeasurable.smul ?_
          (hg.aestronglyMeasurable.comp_snd (μ := (volume : Measure ℝ³)))
        exact (continuous_subtype_val.comp <| Real.continuous_fourierChar.comp
          (continuous_snd.inner continuous_fst :
            Continuous fun z : ℝ³ × ℝ³ => ⟪z.2, z.1⟫_ℝ)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun z => by
        simp [Function.uncurry, Circle.norm_smul, K]
  have hinner : ∀ ξ, ∫ y, K (x - y) * (𝐞 ⟪ξ, y⟫_ℝ • g ξ) = 𝐞 ⟪ξ, x⟫_ℝ • g ξ := by
    intro ξ
    have e1 : ∀ y, K (x - y) * (𝐞 ⟪ξ, y⟫_ℝ • g ξ) =
        (fun z => (𝐞 ⟪ξ, x⟫_ℝ • g ξ) * (𝐞 (-⟪z, ξ⟫_ℝ) • K z)) (x - y) := by
      intro y
      have hc : 𝐞 ⟪ξ, y⟫_ℝ = 𝐞 ⟪ξ, x⟫_ℝ * 𝐞 (-⟪x - y, ξ⟫_ℝ) := by
        rw [← AddChar.map_add_eq_mul]
        congr 1
        rw [inner_sub_left, real_inner_comm x, real_inner_comm y]
        ring
      simp only
      rw [hc, mul_smul]
      simp only [smul_mul_assoc, mul_smul_comm, mul_comm (K (x - y))]
      exact smul_comm _ _ _
    simp_rw [e1]
    rw [integral_sub_left_eq_self (fun z => (𝐞 ⟪ξ, x⟫_ℝ • g ξ) * (𝐞 (-⟪z, ξ⟫_ℝ) • K z)),
      integral_const_mul, fourier_scaledKernel hL]
    by_cases h0 : g ξ = 0
    · simp [h0]
    · rw [hsupp ξ h0, mul_one]
  calc 𝓕⁻ g x = ∫ ξ, ∫ y, K (x - y) * (𝐞 ⟪ξ, y⟫_ℝ • g ξ) := by
        rw [fourierInv_eq]
        simp_rw [hinner]
    _ = ∫ y, ∫ ξ, K (x - y) * (𝐞 ⟪ξ, y⟫_ℝ • g ξ) := (integral_integral_swap hint).symm
    _ = ∫ y, K (x - y) * 𝓕⁻ g y := by
        simp_rw [integral_const_mul, fourierInv_eq]

/-- The Fourier symbol of Δ_j u is integrable: it is continuous with compact support
    when u is integrable, and zero otherwise. -/
lemma integrable_LP_symbol (j : ℤ) (u : ℝ³ → ℂ) :
    Integrable (fun ξ => dyadicBumpScaled j ξ * 𝓕 u ξ) := by
  by_cases hu : Integrable u
  · have hc : Continuous (𝓕 u) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ hu
    exact ((contDiff_dyadicBumpScaled j).continuous.mul hc).integrable_of_hasCompactSupport
      (hasCompactSupport_dyadicBumpScaled j).mul_right
  · have h0 : ∀ ξ, 𝓕 u ξ = 0 := fun ξ => by
      rw [fourier_eq]
      exact integral_undef (by rwa [Real.fourierIntegral_convergent_iff])
    simp [h0]

lemma continuous_LP (j : ℤ) (u : ℝ³ → ℂ) : Continuous (LP j u) :=
  continuous_fourierInv_of_integrable (integrable_LP_symbol j u)

/-- Δ_j u = K_{2^j} * Δ_j u. -/
lemma LP_eq_conv (j : ℤ) (u : ℝ³ → ℂ) (x : ℝ³) :
    LP j u x = ∫ y, scaledKernel ((2 : ℝ) ^ j) (x - y) * LP j u y := by
  have hL : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
  refine fourierInv_eq_conv hL (integrable_LP_symbol j u) (fun ξ hξ => ?_) x
  have hφ : dyadicBumpScaled j ξ ≠ 0 := left_ne_zero_of_mul hξ
  have hlt : ‖ξ‖ < 4 * (2 : ℝ) ^ j :=
    lt_of_not_ge fun h => hφ (dyadicBumpScaled_eq_zero_of_le j h)
  apply wideBump_eq_one
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL), inv_mul_le_iff₀ hL]
  linarith

lemma integral_norm_scaledKernel_rpow {L : ℝ} (hL : 0 < L) (r : ℝ) :
    ∫ z, ‖scaledKernel L z‖ ^ r = (L ^ 3) ^ r * (L ^ 3)⁻¹ * ∫ z, ‖lpKernel z‖ ^ r := by
  have e : ∀ z, ‖scaledKernel L z‖ ^ r = (L ^ 3) ^ r * ‖lpKernel (L • z)‖ ^ r := by
    intro z
    rw [scaledKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg _)]
  simp_rw [e]
  rw [integral_const_mul,
    Measure.integral_comp_smul (μ := volume) (fun w : ℝ³ => ‖lpKernel w‖ ^ r) L,
    finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul, mul_assoc]

lemma integrable_norm_scaledKernel_rpow {L : ℝ} (hL : 0 < L) {r : ℝ} (hr : 0 < r) :
    Integrable (fun z => ‖scaledKernel L z‖ ^ r) := by
  have h := (lpKernel.memLp (ENNReal.ofReal r)).integrable_norm_rpow
    (by simpa using hr) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hr.le] at h
  have e : (fun z => ‖scaledKernel L z‖ ^ r) =
      fun z => (L ^ 3) ^ r * ‖lpKernel (L • z)‖ ^ r := by
    funext z
    rw [scaledKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      Real.mul_rpow (by positivity) (norm_nonneg _)]
  rw [e]
  exact (h.comp_smul hL.ne').const_mul _

lemma norm_LP_le_integral (j : ℤ) (u : ℝ³ → ℂ) (x : ℝ³) :
    ‖LP j u x‖ ≤ ∫ y, ‖scaledKernel ((2 : ℝ) ^ j) (x - y)‖ * ‖LP j u y‖ := by
  rw [LP_eq_conv j u x]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp_rw [norm_mul]

/-- Bernstein, L^p → L^∞: |Δ_j u(x)| ≤ A (2^{3j})^{1/p} ||Δ_j u||_{L^p}. -/
lemma bernstein_pointwise {p : ℝ} (hp : 1 ≤ p) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (j : ℤ) (u : ℝ³ → ℂ), Integrable (fun x => ‖LP j u x‖ ^ p) →
      ∀ x, ‖LP j u x‖ ≤
        A * (((2 : ℝ) ^ j) ^ 3) ^ (1 / p) * (∫ x, ‖LP j u x‖ ^ p) ^ (1 / p) := by
  rcases hp.eq_or_lt with rfl | hp1
  · -- p = 1: bound the kernel in sup norm
    refine ⟨SchwartzMap.seminorm ℝ 0 0 lpKernel, by positivity, fun j u hint x => ?_⟩
    set L := (2 : ℝ) ^ j
    have hL : 0 < L := by positivity
    simp only [Real.rpow_one, div_one] at hint ⊢
    refine (norm_LP_le_integral j u x).trans ?_
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun y => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (hint.const_mul _) (Filter.Eventually.of_forall fun y => ?_)
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [scaledKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
      mul_comm]
    exact mul_le_mul_of_nonneg_right (lpKernel.norm_le_seminorm ℝ _) (by positivity)
  · -- p > 1: Hölder against the kernel in L^{p'}
    set p' := p.conjExponent
    have hpq : p'.HolderConjugate p := (Real.HolderConjugate.conjExponent hp1).symm
    have hp'0 : 0 < p' := hpq.pos
    refine ⟨(∫ z, ‖lpKernel z‖ ^ p') ^ (1 / p'), by positivity, fun j u hint x => ?_⟩
    set L := (2 : ℝ) ^ j
    have hL : 0 < L := by positivity
    set f := LP j u
    have hfm : MemLp f (ENNReal.ofReal p) := by
      refine (integrable_norm_rpow_iff (continuous_LP j u).aestronglyMeasurable
        (by simpa using hpq.symm.pos) ENNReal.ofReal_ne_top).1 ?_
      rw [ENNReal.toReal_ofReal hpq.symm.nonneg]
      exact hint
    have hKm : MemLp (fun y => scaledKernel L (x - y)) (ENNReal.ofReal p') := by
      have hc : Continuous (fun y => scaledKernel L (x - y)) :=
        (continuous_scaledKernel L).comp (continuous_const.sub continuous_id)
      refine (integrable_norm_rpow_iff hc.aestronglyMeasurable
        (by simpa using hp'0) ENNReal.ofReal_ne_top).1 ?_
      rw [ENNReal.toReal_ofReal hp'0.le]
      exact (integrable_norm_scaledKernel_rpow hL hp'0).comp_sub_left x
    have hH := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (Filter.Eventually.of_forall fun y => norm_nonneg (scaledKernel L (x - y)))
      (Filter.Eventually.of_forall fun y => norm_nonneg (f y)) hKm.norm hfm.norm
    refine (norm_LP_le_integral j u x).trans (hH.trans (le_of_eq ?_))
    rw [integral_sub_left_eq_self (fun z => ‖scaledKernel L z‖ ^ p'),
      integral_norm_scaledKernel_rpow hL]
    have hL3 : 0 < L ^ 3 := by positivity
    have e : ((L ^ 3) ^ p' * (L ^ 3)⁻¹) ^ (1 / p') = (L ^ 3) ^ (1 / p) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hL3, ← Real.rpow_mul hL3.le]
      congr 1
      have := hpq.inv_add_inv_eq_one
      field_simp
      field_simp at this
      linarith
    rw [Real.mul_rpow (by positivity) (by positivity), e]
    ring

/-- Bernstein: ||Δ_j u||_{L^q} ≤ C 2^{3(1/p - 1/q)j} ||Δ_j u||_{L^p}, for any `u`.

    Reference: Grafakos, Classical Fourier Analysis, 3rd ed., Ch. 6
    (Bernstein inequalities); Bahouri-Chemin-Danchin, Ch. 2, Prop. 2.1.
    Also Tao, 247B Notes, Theorem 8.5.

    Young's convolution inequality is not needed. The L^p → L^∞ bound is Hölder against
    the reproducing kernel (`bernstein_pointwise`), and L^p → L^q follows by
    |f|^q ≤ ||f||_∞^{q-p} |f|^p.
-/
theorem bernstein_inequality (p q : ℝ) (hp : 1 ≤ p) (hq : p ≤ q) :
    ∃ C : ℝ, ∀ (u : ℝ³ → ℂ) (j : ℤ), Integrable (fun x => ‖LP j u x‖ ^ p) →
      (∫ x, ‖LP j u x‖ ^ q) ^ (1 / q) ≤
        C * (2 : ℝ) ^ (3 * (1 / p - 1 / q) * j) * (∫ x, ‖LP j u x‖ ^ p) ^ (1 / p) := by
  obtain ⟨A, hA0, hA⟩ := bernstein_pointwise hp
  have hp0 : 0 < p := by linarith
  have hq0 : 0 < q := by linarith
  refine ⟨A ^ (1 - p / q), fun u j hint => ?_⟩
  set f := LP j u
  set Y := ∫ x, ‖f x‖ ^ p
  set N := Y ^ (1 / p)
  set L3 := ((2 : ℝ) ^ j) ^ 3
  have hL3 : 0 < L3 := by positivity
  have hY0 : 0 ≤ Y := integral_nonneg fun _ => by positivity
  have hN0 : 0 ≤ N := by positivity
  set B := A * L3 ^ (1 / p)
  have hB0 : 0 ≤ B := by positivity
  have hM : ∀ x, ‖f x‖ ≤ B * N := hA j u hint
  -- interpolation: |f|^q ≤ (B N)^{q-p} |f|^p
  have hX : ∫ x, ‖f x‖ ^ q ≤ (B * N) ^ (q - p) * Y := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
      (hint.const_mul _) (Filter.Eventually.of_forall fun x => ?_)
    have e : ‖f x‖ ^ q = ‖f x‖ ^ (q - p) * ‖f x‖ ^ p := by
      rw [← Real.rpow_add' (norm_nonneg _) (by linarith)]
      ring_nf
    change ‖f x‖ ^ q ≤ (B * N) ^ (q - p) * ‖f x‖ ^ p
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) (hM x) (by linarith)) (by positivity)
  have hYN : Y = N ^ p := by
    rw [← Real.rpow_mul hY0, one_div_mul_cancel hp0.ne', Real.rpow_one]
  have key : ((B * N) ^ (q - p) * Y) ^ (1 / q) = B ^ (1 - p / q) * N := by
    rw [hYN, Real.mul_rpow hB0 hN0, mul_assoc, ← Real.rpow_add' hN0 (by linarith),
      sub_add_cancel, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hB0,
      ← Real.rpow_mul hN0, mul_one_div_cancel hq0.ne', Real.rpow_one]
    congr 2
    field_simp
  have hB : B ^ (1 - p / q) = A ^ (1 - p / q) * (2 : ℝ) ^ (3 * (1 / p - 1 / q) * j) := by
    rw [Real.mul_rpow hA0 (by positivity), ← Real.rpow_mul hL3.le]
    congr 1
    have e : L3 = (2 : ℝ) ^ ((3 * j : ℤ) : ℝ) := by
      change ((2 : ℝ) ^ j) ^ 3 = _
      rw [Real.rpow_intCast, ← zpow_natCast, ← zpow_mul, mul_comm]
      norm_num
    rw [e, ← Real.rpow_mul (by norm_num)]
    congr 1
    push_cast
    field_simp
  calc (∫ x, ‖f x‖ ^ q) ^ (1 / q) ≤ ((B * N) ^ (q - p) * Y) ^ (1 / q) :=
        Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hX (by positivity)
    _ = _ := by rw [key, hB]

-- ============================================================
-- 6. THE SQUARE FUNCTION ESTIMATE
-- ============================================================

/-- The square function: ||(Σ_j |Δ_j u|^2)^{1/2}||_{L^p} ≤ C ||u||_{L^p}.

    Reference: Grafakos, Classical Fourier Analysis, 3rd ed., Ch. 6
    (Littlewood-Paley theorem); Bahouri-Chemin-Danchin, Ch. 2, Thm. 2.3.
    Also Tao, 247B Notes, Theorem 8.4.

    The statement is true as formalized: if `u` is not integrable then `𝓕 u = 0` and every
    Δ_j u vanishes, and otherwise it is the classical theorem. The proof for p ≠ 2 needs
    Calderón-Zygmund theory (the Mikhlin multiplier theorem or the vector-valued
    Hörmander condition), which Mathlib does not have yet. The case p = 2 for Schwartz
    functions is `square_function_estimate_two` below. Nothing else in this project uses
    this theorem.
-/
theorem square_function_estimate (p : ℝ) (hp : 1 < p) :
    ∃ C : ℝ, ∀ u : ℝ³ → ℂ, Integrable (fun x => ‖u x‖ ^ p) →
      (∫ x, (∑' j : ℤ, ‖LP j u x‖ ^ 2) ^ (p / 2)) ^ (1 / p) ≤
        C * (∫ x, ‖u x‖ ^ p) ^ (1 / p) := by
  sorry
  -- Reference for the proof:
  -- Grafakos, Classical Fourier Analysis, 3rd ed., Ch. 6.
  -- Bahouri-Chemin-Danchin, Ch. 2, Thm. 2.3.
  -- Tao, 247B Notes, Theorem 8.4.

-- ------------------------------------------------------------
-- 6b. The case p = 2, by almost orthogonality
-- ------------------------------------------------------------

/-- φ_j(ξ) ≠ 0 only for the two indices j = m - 1, m, where 2^m ≤ |ξ| < 2^{m+1}. -/
lemma dyadicBumpScaled_eq_zero_of_not_mem (ξ : ℝ³) (hξ : ξ ≠ 0) (j : ℤ)
    (hj : j ∉ ({Int.log 2 ‖ξ‖ - 1, Int.log 2 ‖ξ‖} : Finset ℤ)) : dyadicBumpScaled j ξ = 0 := by
  set m := Int.log 2 ‖ξ‖
  have hpos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hlo : (2 : ℝ) ^ m ≤ ‖ξ‖ := by
    simpa using Int.zpow_log_le_self (b := 2) (by norm_num) hpos
  have hhi : ‖ξ‖ < (2 : ℝ) ^ (m + 1) := by
    simpa using Int.lt_zpow_succ_log_self (b := 2) (by norm_num) ‖ξ‖
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  rcases lt_or_gt_of_ne hj.2 with h | h
  · -- j ≤ m - 2: the support of φ_j lies inside |ξ| < 2^m
    apply dyadicBumpScaled_eq_zero_of_le
    have : j + 2 ≤ m := by omega
    calc 4 * (2 : ℝ) ^ j = (2 : ℝ) ^ (j + 2) := by
          rw [zpow_add₀ (by norm_num)]; norm_num; ring
      _ ≤ (2 : ℝ) ^ m := zpow_le_zpow_right₀ (by norm_num) this
      _ ≤ ‖ξ‖ := hlo
  · -- j ≥ m + 1: φ_j vanishes on |ξ| ≤ 2^j
    apply dyadicBumpScaled_eq_zero_of_le'
    exact hhi.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))

lemma summable_norm_sq_dyadicBumpScaled (ξ : ℝ³) :
    Summable (fun j : ℤ => ‖dyadicBumpScaled j ξ‖ ^ 2) := by
  by_cases hξ : ξ = 0
  · subst hξ
    have h0 : ∀ j : ℤ, dyadicBumpScaled j 0 = 0 := fun j =>
      dyadicBumpScaled_eq_zero_of_le' j (by rw [norm_zero]; positivity)
    simp [h0]
  · exact summable_of_ne_finset_zero (s := {Int.log 2 ‖ξ‖ - 1, Int.log 2 ‖ξ‖})
      fun j hj => by simp [dyadicBumpScaled_eq_zero_of_not_mem ξ hξ j hj]

/-- Almost orthogonality: Σ_j |φ_j(ξ)|² ≤ 2. -/
lemma sum_norm_sq_dyadicBumpScaled_le (ξ : ℝ³) (s : Finset ℤ) :
    ∑ j ∈ s, ‖dyadicBumpScaled j ξ‖ ^ 2 ≤ 2 := by
  by_cases hξ : ξ = 0
  · subst hξ
    have h0 : ∀ j : ℤ, dyadicBumpScaled j 0 = 0 := fun j =>
      dyadicBumpScaled_eq_zero_of_le' j (by rw [norm_zero]; positivity)
    simp [h0]
  set m := Int.log 2 ‖ξ‖
  have hle : ∀ j, ‖dyadicBumpScaled j ξ‖ ^ 2 ≤ 1 := fun j =>
    pow_le_one₀ (norm_nonneg _) (norm_dyadicBumpScaled_le_one j ξ)
  calc ∑ j ∈ s, ‖dyadicBumpScaled j ξ‖ ^ 2
      = ∑ j ∈ s ∩ {m - 1, m}, ‖dyadicBumpScaled j ξ‖ ^ 2 := by
        refine (Finset.sum_subset Finset.inter_subset_left fun j hjs hj => ?_).symm
        have hjm : j ∉ ({m - 1, m} : Finset ℤ) := fun h => hj (Finset.mem_inter.mpr ⟨hjs, h⟩)
        simp [dyadicBumpScaled_eq_zero_of_not_mem ξ hξ j hjm]
    _ ≤ ∑ j ∈ ({m - 1, m} : Finset ℤ), ‖dyadicBumpScaled j ξ‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun _ _ _ => by positivity
    _ ≤ ∑ _j ∈ ({m - 1, m} : Finset ℤ), (1 : ℝ) := Finset.sum_le_sum fun j _ => hle j
    _ ≤ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (Finset.card_le_two : ({m - 1, m} : Finset ℤ).card ≤ 2)

/-- The square function estimate for p = 2:
    ||(Σ_j |Δ_j u|²)^{1/2}||²_{L²} ≤ 2 ||u||²_{L²}. -/
theorem square_function_estimate_two (u : 𝓢(ℝ³, ℂ)) :
    ∫ x, ∑' j : ℤ, ‖LP j u x‖ ^ 2 ≤ 2 * ∫ x, ‖u x‖ ^ 2 := by
  have hLP : ∀ j, Integrable (fun x => ‖LP j u x‖ ^ 2) := fun j => by
    rw [← coe_LPs]
    exact integrable_norm_sq_of_schwartz _
  have hsym : ∀ j, Integrable (fun ξ => ‖dyadicBumpScaled j ξ * 𝓕 (u : ℝ³ → ℂ) ξ‖ ^ 2) :=
    fun j => by simpa only [fourier_LPs_apply] using integrable_norm_sq_of_schwartz (𝓕 (LPs j u))
  have hfin : ∀ s : Finset ℤ, ∑ j ∈ s, ∫ x, ‖LP j u x‖ ^ 2 ≤ 2 * ∫ x, ‖u x‖ ^ 2 := by
    intro s
    simp_rw [integral_norm_sq_LP]
    rw [← integral_finsetSum _ fun j _ => hsym j, ← integral_norm_sq_fourier u,
      ← integral_const_mul]
    refine integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => by positivity)
      ((integrable_norm_sq_of_schwartz (𝓕 u)).const_mul 2)
      (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [norm_mul, mul_pow, ← Finset.sum_mul, fourier_coe]
    exact mul_le_mul_of_nonneg_right (sum_norm_sq_dyadicBumpScaled_le ξ s) (by positivity)
  have hnorm : ∀ j, ∫ x, ‖‖LP j u x‖ ^ 2‖ = ∫ x, ‖LP j u x‖ ^ 2 := fun j => by
    simp only [norm_pow, norm_norm]
  have hsum : Summable (fun j : ℤ => ∫ x, ‖‖LP j u x‖ ^ 2‖) := by
    simp_rw [hnorm]
    exact summable_of_sum_le (fun j => integral_nonneg fun _ => by positivity) hfin
  rw [← integral_tsum_of_summable_integral_norm hLP hsum]
  exact Real.tsum_le_of_sum_le (fun j => integral_nonneg fun _ => by positivity) hfin

-- ============================================================
-- 7. THE BESOV BOUND
-- ============================================================

/-- Each Besov block decays geometrically in |j|. -/
lemma besov_term_le (j : ℤ) (u : 𝓢(ℝ³, ℂ)) :
    (∫ x, ‖LP j u x‖ ^ 3) ^ (1 / 3 : ℝ) ≤
      bernsteinConst * (Real.sqrt 2)⁻¹ ^ j.natAbs *
        (Real.sqrt (∫ x, ‖u x‖ ^ 2) + Real.sqrt (∫ x, ‖fderiv ℝ u x‖ ^ 2)) := by
  refine (bernstein_two_three j u).trans ?_
  set a := ∫ x, ‖LP j u x‖ ^ 2
  have hA := Real.sqrt_nonneg (∫ x, ‖u x‖ ^ 2)
  have hB := Real.sqrt_nonneg (∫ x, ‖fderiv ℝ u x‖ ^ 2)
  have hc := bernsteinConst_nonneg
  have hq : 0 < Real.sqrt 2 := by positivity
  rw [mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · -- j ≥ 0: use the derivative bound
    have key : (2 : ℝ) ^ n * Real.sqrt a ≤ Real.sqrt (∫ x, ‖fderiv ℝ u x‖ ^ 2) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 ^ n), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by simpa using sq_zpow_mul_integral_norm_sq_LP_le n u)
    have h2n : (Real.sqrt 2)⁻¹ ^ n * (2 : ℝ) ^ n = Real.sqrt 2 ^ n := by
      have e : (2 : ℝ) ^ n = Real.sqrt 2 ^ n * Real.sqrt 2 ^ n := by
        rw [← mul_pow, Real.mul_self_sqrt (by norm_num)]
      rw [e, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hq.ne'), one_mul]
    simp only [zpow_natCast, Int.natAbs_natCast]
    calc Real.sqrt 2 ^ n * Real.sqrt a = (Real.sqrt 2)⁻¹ ^ n * ((2 : ℝ) ^ n * Real.sqrt a) := by
          rw [← mul_assoc, h2n]
      _ ≤ (Real.sqrt 2)⁻¹ ^ n * Real.sqrt (∫ x, ‖fderiv ℝ u x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · -- j < 0: use the L² bound
    have key : Real.sqrt a ≤ Real.sqrt (∫ x, ‖u x‖ ^ 2) :=
      Real.sqrt_le_sqrt (integral_norm_sq_LP_le _ u)
    simp only [zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast, inv_pow]
    exact mul_le_mul_of_nonneg_left (key.trans (by linarith)) (by positivity)

/-- The Besov bound: ||u||_{B^0_{3,1}} ≤ C (||u||_{L^2} + ||∇u||_{L^2}), i.e. H¹ ⊂ B^0_{3,1}.

    The earlier version, ||u||_{B^0_{3,1}} ≤ C ||∇u||_{L^2}, is false for every `C`:
    under u ↦ u(2^k ·) the left side scales like 2^{-k} and the right side like
    2^{-k/2}, so k → -∞ breaks it. The L² term repairs the low frequencies.

    Proof: by `bernstein_two_three`, ||Δ_j u||_{L^3} ≲ 2^{j/2} ||Δ_j u||_{L^2}. For j < 0
    use ||Δ_j u||_{L^2} ≤ ||u||_{L^2}; for j ≥ 0 use ||Δ_j u||_{L^2} ≤ 2^{-j} ||∇u||_{L^2}.
    So each block is bounded by 2^{-|j|/2} (||u||_{L^2} + ||∇u||_{L^2}), a convergent series.
-/
theorem besov_bound :
    ∃ C : ℝ, ∀ u : 𝓢(ℝ³, ℂ),
      BesovNorm u ≤
        C * ((∫ x, ‖u x‖ ^ 2) ^ (1 / 2 : ℝ) + (∫ x, ‖fderiv ℝ u x‖ ^ 2) ^ (1 / 2 : ℝ)) := by
  set r := (Real.sqrt 2)⁻¹
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ (by rw [Real.lt_sqrt] <;> norm_num)
  have hs : Summable (fun j : ℤ => r ^ j.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using summable_geometric_of_lt_one hr0 hr1
  refine ⟨bernsteinConst * ∑' j : ℤ, r ^ j.natAbs, fun u => ?_⟩
  simp_rw [← Real.sqrt_eq_rpow]
  set K := Real.sqrt (∫ x, ‖u x‖ ^ 2) + Real.sqrt (∫ x, ‖fderiv ℝ u x‖ ^ 2)
  have hK : 0 ≤ K := by positivity
  have hc := bernsteinConst_nonneg
  refine Real.tsum_le_of_sum_le
    (fun j => Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _) fun s => ?_
  calc ∑ j ∈ s, (∫ x, ‖LP j u x‖ ^ 3) ^ (1 / 3 : ℝ)
      ≤ ∑ j ∈ s, bernsteinConst * r ^ j.natAbs * K := Finset.sum_le_sum fun j _ => besov_term_le j u
    _ = bernsteinConst * K * ∑ j ∈ s, r ^ j.natAbs := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ bernsteinConst * K * ∑' j : ℤ, r ^ j.natAbs :=
        mul_le_mul_of_nonneg_left (hs.sum_le_tsum s fun j _ => by positivity) (by positivity)
    _ = bernsteinConst * (∑' j : ℤ, r ^ j.natAbs) * K := by ring
