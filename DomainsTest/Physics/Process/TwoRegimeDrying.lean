/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.Process.TwoRegimeDrying
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Piecewise

/-! # Two-regime drying checks -/

open Engineering.Process.Drying Filter Real Set
open scoped Topology

private lemma fixture_linear_deriv (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 7 - 2 * s) (-2) t := by
  simpa using ((hasDerivAt_id t).const_mul 2).const_sub 7

private lemma fixture_falling_deriv (k t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 1 + 2 * exp (-k * (s - 2))) (2 * (exp (-k * (t - 2)) * -k)) t := by
  have h := (((hasDerivAt_id t).sub_const 2).const_mul (-k)).exp
  simpa using (h.const_mul 2).const_add 1

-- For the fixture Xeq = 1, Xc = 3, X0 = 7 and c = 2, compute the slopes at tc = 2.
private lemma fixture_slopes (k : ℝ) :
    HasDerivWithinAt (moistureTrajectory 1 3 7 2 k) (-2) (Iic 2) 2 ∧
    HasDerivWithinAt (moistureTrajectory 1 3 7 2 k) (2 * -k) (Ici 2) 2 := by
  rw [moistureTrajectory_of_critical_lt_initial (by norm_num : (3 : ℝ) < 7)]
  dsimp only
  rw [show ((7 : ℝ) - 3) / 2 = 2 by norm_num, show (3 : ℝ) - 1 = 2 by norm_num]
  have hL := fixture_linear_deriv 2
  have hR : HasDerivAt (fun t : ℝ ↦ 1 + 2 * exp (-k * (t - 2))) (2 * -k) 2 := by
    simpa only [sub_self, mul_zero, exp_zero, one_mul] using fixture_falling_deriv k 2
  refine ⟨hL.hasDerivWithinAt.congr_of_mem (piecewise_eqOn _ _ _) self_mem_Iic,
    hR.hasDerivWithinAt.congr_of_mem ?_ self_mem_Ici⟩
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht
  · rw [piecewise_eq_of_mem _ _ _ self_mem_Iic]
    norm_num
  · exact piecewise_eq_of_notMem _ _ _ (not_le.mpr ht)

-- The unequal slopes -2 and -4 still give a continuous trajectory, but not a derivative.
example : ContinuousAt (moistureTrajectory 1 3 7 2 2) 2 ∧
    ¬ DifferentiableAt ℝ (moistureTrajectory 1 3 7 2 2) 2 := by
  obtain ⟨hl, hr⟩ := fixture_slopes 2
  refine ⟨?_, ?_⟩
  · rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := (2 : ℝ))]
    exact hl.continuousWithinAt.union hr.continuousWithinAt
  · intro hd
    have hle := hl.derivWithin (uniqueDiffWithinAt_Iic 2)
    have hge := hr.derivWithin (uniqueDiffWithinAt_Ici 2)
    rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 2)] at hle
    rw [hd.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 2)] at hge
    norm_num at hle hge
    rw [hle] at hge
    norm_num at hge

-- The derivatives on either side tend to -2 and -2k, independently of the value at the join.
private lemma fixture_deriv_limits (k : ℝ) :
    Tendsto (deriv (moistureTrajectory 1 3 7 2 k)) (𝓝[<] 2) (𝓝 (-2)) ∧
    Tendsto (deriv (moistureTrajectory 1 3 7 2 k)) (𝓝[>] 2) (𝓝 (2 * -k)) := by
  rw [moistureTrajectory_of_critical_lt_initial (by norm_num : (3 : ℝ) < 7)]
  dsimp only
  rw [show ((7 : ℝ) - 3) / 2 = 2 by norm_num, show (3 : ℝ) - 1 = 2 by norm_num]
  constructor
  · apply tendsto_const_nhds.congr'
    apply eventually_nhdsWithin_of_forall
    intro t ht
    symm
    apply ((fixture_linear_deriv t).congr_of_eventuallyEq ?_).deriv
    exact (eventually_lt_nhds (show t < 2 from ht)).mono fun _ h ↦ piecewise_eq_of_mem _ _ _ h.le
  · let d : ℝ → ℝ := fun t ↦ 2 * (exp (-k * (t - 2)) * -k)
    have hd : Continuous d := continuous_const.mul
      ((Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))).mul
        continuous_const)
    have hdt : Tendsto d (𝓝[>] 2) (𝓝 (2 * -k)) := by
      simpa only [d, sub_self, mul_zero, exp_zero, one_mul] using
        ((hd.continuousAt : ContinuousAt d 2).continuousWithinAt (s := Ioi 2)).tendsto
    apply hdt.congr'
    apply eventually_nhdsWithin_of_forall
    intro t ht
    symm
    apply ((fixture_falling_deriv k t).congr_of_eventuallyEq ?_).deriv
    exact (eventually_gt_nhds (show 2 < t from ht)).mono fun _ h ↦
      piecewise_eq_of_notMem _ _ _ (not_le.mpr h)

example : ¬ ContinuousAt (deriv (moistureTrajectory 1 3 7 2 2)) 2 := by
  intro hc
  obtain ⟨hl, hr⟩ := fixture_deriv_limits 2
  have hleft := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hl
  have hright := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hr
  rw [hleft] at hright
  norm_num at hright

-- With coefficient 1, both slopes equal -2 and the derivative is continuous at the switch.
example : HasDerivAt (moistureTrajectory 1 3 7 2 1) (-2) 2 ∧
    ContinuousAt (deriv (moistureTrajectory 1 3 7 2 1)) 2 := by
  obtain ⟨hl, hr⟩ := fixture_slopes 1
  norm_num at hr
  have hjoin : HasDerivAt (moistureTrajectory 1 3 7 2 1) (-2) 2 := by
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using hl.union hr
  refine ⟨hjoin, ?_⟩
  obtain ⟨hliml, hlimr⟩ := fixture_deriv_limits 1
  norm_num at hlimr
  rw [continuousAt_iff_punctured_nhds, hjoin.deriv, ← Iio_union_Ioi, nhdsWithin_union, tendsto_sup]
  exact ⟨hliml, hlimr⟩

-- At the critical initial moisture the derivative at time zero is -6, not the unused -2.
example : HasDerivAt (moistureTrajectory 1 3 3 2 3) (-6) 0 := by
  rw [moistureTrajectory_of_initial_le_critical (by norm_num : (3 : ℝ) ≤ 3)]
  have harg : HasDerivAt (fun t : ℝ ↦ -3 * t) (-3) 0 := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id (0 : ℝ)).const_mul (-3)
  have h := (harg.exp.const_mul (2 : ℝ)).const_add 1
  convert h using 1 <;> norm_num

-- A public client obtains continuous differentiability at the switch using the physical
-- parameters ms = 6, A = 3, Nc = 4 and kd = 1, hence c = 2 and tc = 2.
example : ContinuousAt (deriv (moistureTrajectory 1 3 7 (3 * 4 / 6) 1)) 2 := by
  have h := two_regime_drying_with_equilibrium_floor
    (Xeq := 1) (Xc := 3) (X0 := 7) (ms := 6) (A := 3) (Nc := 4) (kd := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hmatch := (h.2.2.2.1 (by norm_num)).2.2.2.2.2.2
  have hc : (3 : ℝ) * 4 / 6 = 2 := by norm_num
  have htc : ((7 : ℝ) - 3) / (3 * 4 / 6) = 2 := by norm_num
  rw [htc] at hmatch
  exact hmatch.mpr (by norm_num)

-- With kd = 2, the slopes -2 and -4 do not match at the internal switch.
example : ¬ DifferentiableAt ℝ (moistureTrajectory 1 3 7 (3 * 4 / 6) 2) 2 ∧
    ¬ ContinuousAt (deriv (moistureTrajectory 1 3 7 (3 * 4 / 6) 2)) 2 := by
  have h := two_regime_drying_with_equilibrium_floor
    (Xeq := 1) (Xc := 3) (X0 := 7) (ms := 6) (A := 3) (Nc := 4) (kd := 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hswitch := h.2.2.2.1 (by norm_num)
  have hdiff := hswitch.2.2.2.2.2.1
  have hcont := hswitch.2.2.2.2.2.2
  have htc : ((7 : ℝ) - 3) / (3 * 4 / 6) = 2 := by norm_num
  have hne : (2 : ℝ) * (3 - 1) ≠ 3 * 4 / 6 := by norm_num
  rw [htc] at hdiff hcont
  exact ⟨fun hd ↦ hne (hdiff.mp hd), fun hc ↦ hne (hcont.mp hc)⟩

-- At a critical start, the public falling-rate law gives slope -6 at time zero.
example : HasDerivAt (moistureTrajectory 1 3 3 (3 * 4 / 6) 3) (-6) 0 := by
  have h := two_regime_drying_with_equilibrium_floor
    (Xeq := 1) (Xc := 3) (X0 := 3) (ms := 6) (A := 3) (Nc := 4) (kd := 3)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hderiv := (h.2.2.2.2 (by norm_num)).1 0
  have hzero : moistureTrajectory 1 3 3 (3 * 4 / 6) 3 0 = 3 := h.1
  have hslope : (-3 : ℝ) * (3 - 1) = -6 := by norm_num
  rw [hzero, hslope] at hderiv
  exact hderiv

-- With the critical moisture below equilibrium (`Xc = 1 < Xeq = 2 < X0 = 3`), the
-- equilibrium-floor statement still gives the starting value and continuity.
example : moistureTrajectory 2 1 3 (3 * 4 / 6) 3 0 = 3 ∧
    Continuous (moistureTrajectory 2 1 3 (3 * 4 / 6) 3) :=
  let h := WantedExt.Physics.twoRegime_drying_equilibriumFloor
    (Xeq := 2) (Xc := 1) (X0 := 3) (ms := 6) (A := 3) (Nc := 4) (kd := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  ⟨h.1, h.2.1⟩

-- In the switching regime the moisture is linear up to the switch time `tc = 6 * 4 / 12 = 2`.
example : moistureTrajectory 1 3 7 (3 * 4 / 6) 3 1 = 7 - 3 * 4 / 6 * 1 :=
  ((WantedExt.Physics.twoRegime_drying_equilibriumFloor
    (Xeq := 1) (Xc := 3) (X0 := 7) (ms := 6) (A := 3) (Nc := 4) (kd := 3)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2.1
    (by norm_num) (by norm_num)).2.2.1 1 (by norm_num) (by norm_num)

#print axioms WantedExt.Physics.twoRegime_drying_equilibriumFloor
