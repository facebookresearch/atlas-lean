/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.PitotStaticSpeed
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Pitot-static speed tests

`PhyslibExtTest.EarthScience.PitotStaticSpeed.decaying_flow` applies
`PhyslibExt.Physics.ideal_incompressible_pitot_static_speed` to the velocity
`u x = -x`, pressure `P x = 1 - ‖x‖ ^ 2`, zero potential, density two and
streamline `γ t = c * exp (-t) • e₀`, with `c ≥ 0`. Its speed approaches zero
as the integer parameters tend to infinity, while its pressure approaches one.
For `c = 1`, stagnation is never attained at a finite parameter.

The examples consume the pressure identity, square-root formula, nonnegativity,
uniqueness and equal-pressure equivalence for positive reference speed, exclude
a negative candidate despite its squared-pressure identity, and check the same
flow at zero reference speed.

## References

Source: MIT OpenCourseWare, *Unified Engineering*, Fluids Lab 1 lecture notes (2005),
“Bernoulli Equation”, “Pitot-Static Tube”, and “Airspeed Measurement”:
https://ocw.mit.edu/courses/16-01-unified-engineering-i-ii-iii-iv-fall-2005-spring-2006/122da0ffdc4a15d958685358dde118f3_sp7_notes.pdf
-/

namespace PhyslibExtTest.EarthScience.PitotStaticSpeed

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "e₀" => EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

private lemma decaying_flow (c : ℝ) (hc : 0 ≤ c) :
    c ^ 2 = c ^ 2 ∧
    c = Real.sqrt (c ^ 2) ∧
    0 ≤ c ^ 2 ∧
    (∀ W : ℝ, (0 ≤ W ∧ c ^ 2 = W ^ 2) ↔ W = c) ∧
    (c = 0 ↔ 1 = 1 - c ^ 2) := by
  let u : E → E := fun x => -x
  let P : E → ℝ := fun x => 1 - ‖x‖ ^ 2
  let γ : ℝ → E := fun t => (c * Real.exp (-t)) • e₀
  have hu (x : E) : DifferentiableAt ℝ u x := (differentiableAt_id).neg
  have hP (x : E) : DifferentiableAt ℝ P x :=
    (differentiableAt_const _).sub (differentiableAt_id.norm_sq ℝ)
  have hγ : IsIntegralCurveOn γ (fun _ => u) Set.univ := by
    intro t _
    have h := ((((hasDerivAt_id t).neg).exp).const_mul c).smul_const e₀
    simpa [γ, u, neg_smul, mul_neg] using h
  have hEuler (x : E) : @inner ℝ _ _ (u x) ((fderiv ℝ u x) (u x)) +
      (1 / 2) * (fderiv ℝ P x) (u x) +
      (fderiv ℝ (fun _ : E => (0 : ℝ)) x) (u x) = 0 := by
    have hdu : HasFDerivAt u (-ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).neg
    have hdP : HasFDerivAt P (0 - 2 • innerSL ℝ x) x :=
      (hasFDerivAt_const (1 : ℝ) x).sub (hasStrictFDerivAt_norm_sq x).hasFDerivAt
    rw [hdu.fderiv, hdP.fderiv, fderiv_fun_const]
    simp [u, innerSL_apply_apply]
  have hnorm (t : ℝ) : ‖u (γ t)‖ = c * Real.exp (-t) := by
    simp [u, γ, norm_smul, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_nonneg hc]
  have hrest : Filter.Tendsto (fun n : ℕ => ‖u (γ (n : ℝ))‖)
      Filter.atTop (nhds 0) := by
    simp_rw [hnorm]
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul c
  have hpressure : Filter.Tendsto (fun n : ℕ => P (γ (n : ℝ)))
      Filter.atTop (nhds 1) := by
    have hn : ∀ n : ℕ, ‖γ (n : ℝ)‖ = ‖u (γ (n : ℝ))‖ := by
      intro n
      simp [u]
    simpa [P, hn] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hrest.pow 2)
  have h := PhyslibExt.Physics.ideal_incompressible_pitot_static_speed u P
    (fun _ => 0) 2 c (1 - c ^ 2) 1 (by norm_num) hc γ Set.univ
    isOpen_univ isPreconnected_univ hγ (fun t _ => hu (γ t))
    (fun t _ => hP (γ t)) (fun _ _ => differentiableAt_const _)
    (fun t _ => hEuler (γ t)) 0 (Set.mem_univ _)
    (by simp [P, γ, norm_smul, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hc])
    (by simpa using hnorm 0) (fun n => (n : ℝ)) (fun _ => Set.mem_univ _)
    hpressure hrest tendsto_const_nhds
  simpa using h

example : (1 : ℝ) ^ 2 = 1 ∧ (1 : ℝ) = Real.sqrt 1 ∧ 0 ≤ (1 : ℝ) := by
  have h := decaying_flow 1 (by norm_num)
  refine ⟨h.1.trans (one_pow 2), ?_, ?_⟩
  · exact h.2.1.trans (congrArg Real.sqrt (one_pow 2 : (1 : ℝ) ^ 2 = 1))
  · have hnonneg := h.2.2.1
    rw [one_pow] at hnonneg
    exact hnonneg

example (W : ℝ) : (0 ≤ W ∧ 1 = W ^ 2) ↔ W = 1 := by
  simpa using (decaying_flow 1 (by norm_num)).2.2.2.1 W

example : (1 : ℝ) = (-1 : ℝ) ^ 2 ∧ ¬ (0 ≤ (-1 : ℝ) ∧ 1 = (-1 : ℝ) ^ 2) := by
  refine ⟨by norm_num, ?_⟩
  intro hnegative
  have h := ((decaying_flow 1 (by norm_num)).2.2.2.1 (-1)).mp
    (by simpa only [one_pow] using hnegative)
  norm_num at h

example : ¬ ((1 : ℝ) = 1 - (1 : ℝ) ^ 2) := by
  intro hequal
  have h := (decaying_flow 1 (by norm_num)).2.2.2.2.mpr hequal
  norm_num at h

example : (0 : ℝ) = Real.sqrt 0 ∧
    (∀ W : ℝ, (0 ≤ W ∧ 0 = W ^ 2) ↔ W = 0) ∧ (1 : ℝ) = 1 - (0 : ℝ) ^ 2 := by
  have h := decaying_flow 0 (by norm_num)
  have hzero : (0 : ℝ) ^ 2 = 0 := zero_pow (by decide)
  exact ⟨h.2.1.trans (congrArg Real.sqrt hzero), (fun W => by simpa only [hzero] using h.2.2.2.1 W),
    h.2.2.2.2.mp rfl⟩

end PhyslibExtTest.EarthScience.PitotStaticSpeed
