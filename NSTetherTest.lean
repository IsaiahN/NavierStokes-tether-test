/-
Copyright (c) 2026 Isaiah Nwukor. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Isaiah Nwukor
-/
import NSTetherTest.LittlewoodPaley
import NSTetherTest.StructureNavierStokes
import NSTetherTest.Clay

/-!
# The Tether Composition: Navier-Stokes Regularity

This file composes the LP/Besov bound (from the Littlewood-Paley file)
with the conditional gradient bound (from Verreault's formalization).

Imports:
1. The LP/Besov file (NSTetherTest/LittlewoodPaley.lean)
2. The BKM-type gradient bound (NSTetherTest/StructureNavierStokes.lean, from Zenodo 22902768)
-/

open Real Set MeasureTheory

-- ============================================================
-- 1. THE BESOV BOUND (from the LP/Besov file)
-- ============================================================

-- The Besov bound is `besov_bound` from `LittlewoodPaley.lean`.
#check @besov_bound

-- ============================================================
-- 2. THE CONDITIONAL GRADIENT BOUND (from Verreault's file)
-- ============================================================

-- The gradient bound is `velocity_gradient_bound_of_vorticity_bound` from
-- `StructureNavierStokes.lean`.
#check @velocity_gradient_bound_of_vorticity_bound

-- ============================================================
-- 3. THE TARGET
-- ============================================================

-- Statement (A) of the Clay problem, from `Clay.lean`. The theorems below are conditional
-- statements about a solution assumed to exist for all time, and are not this statement.
#check @ClayStatementA

-- ============================================================
-- 4. THE VORTICITY BOUND
-- ============================================================

/-- The unconditional vorticity bound: for a finite-energy solution whose initial
    vorticity is bounded, the vorticity stays bounded on every finite interval.

    This is the open step. Without the finite-energy and initial-data hypotheses
    it is false: u(t, x) = (x₁² + 2νt, 0, 0) with p = 0 solves the equations and
    has vorticity (0, 0, -2x₁). We have not checked that this formulation is
    equivalent to the Clay problem, which asks for existence of a smooth solution
    from given initial data; here the solution is assumed to exist for all time.

    `besov_bound` cannot supply it directly: that lemma is about scalar Schwartz
    functions `ℝ³ → ℂ` at a fixed time, while what is needed is a bound on the
    vector field `omega t : g → g` uniform in t. -/
theorem unconditional_vorticity_bound
    (u : ℝ → g → g) (p : ℝ → g → ℝ) (omega : ℝ → g → g)
    (nu : ℝ) (h_nu : 0 < nu)
    (h_NS : NavierStokes3DSystem u p nu h_nu)
    (h_vort : VorticityTransportEquation u omega nu h_nu)
    (h_curl : ∀ t x, curl_3d (u t) x = omega t x)
    (h_energy : ∀ t, Integrable (fun x => ‖u t x‖ ^ 2))
    (h_init : ∃ M₀ : ℝ, ∀ x, ‖omega 0 x‖ ≤ M₀) (T : ℝ) :
    ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖omega t x‖ ≤ M := by
  sorry

-- ============================================================
-- 5. THE COMPOSITION (REFUSED)
-- ============================================================

/-- The gradient bound: under the vorticity bound and a pointwise Biot-Savart
    control on [0, T], the velocity gradient is bounded uniformly on [0, T].

    Refused: by `biotSavartControl_iff_gradient_bound`, once the vorticity is bounded the
    hypothesis `h_BS` is equivalent to the conclusion. It is kept so the record shows
    what was held and why it was given up; it should not be composed over. -/
theorem navier_stokes_smoothness
    (u : ℝ → g → g) (p : ℝ → g → ℝ) (omega : ℝ → g → g)
    (nu : ℝ) (h_nu : 0 < nu)
    (h_NS : NavierStokes3DSystem u p nu h_nu)
    (h_vort : VorticityTransportEquation u omega nu h_nu)
    (h_curl : ∀ t x, curl_3d (u t) x = omega t x)
    (h_energy : ∀ t, Integrable (fun x => ‖u t x‖ ^ 2))
    (h_init : ∃ M₀ : ℝ, ∀ x, ‖omega 0 x‖ ≤ M₀)
    (T : ℝ) (h_BS : BiotSavartControl u omega T) :
    ∃ C_grad : ℝ, ∀ t ∈ Icc 0 T, ∀ x, ‖fderiv ℝ (u t) x‖ ≤ C_grad :=
  velocity_gradient_bound_of_vorticity_bound u omega T h_BS
    (unconditional_vorticity_bound u p omega nu h_nu h_NS h_vort h_curl h_energy h_init T)
