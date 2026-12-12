/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Networking.NetworkCalculusOutputArrival
import CSLibExt.Algorithms.Networking.NetworkCalculusContinuousService
import Mathlib.Tactic.NormNum

/-! # Regressions for the output arrival bound and the service left-value witness -/

namespace Cslib.Algorithms.Networking.NetworkCalculus

open scoped NNReal ENNReal
open ExtendedCurve

private noncomputable def ramp : ExtendedCurve where
  toOrderHom := ⟨ENNReal.ofReal, fun _ _ hab => ENNReal.ofReal_le_ofReal hab⟩
  zero_of_neg ht := ENNReal.ofReal_eq_zero.2 ht.le

private theorem ramp_apply (t : ℝ) : ramp t = ENNReal.ofReal t := rfl

private theorem ramp_finite : ramp.IsFinite := fun _ => ENNReal.ofReal_ne_top

-- Hold arrivals until time two, then release the backlog at once.
private noncomputable def buffered : ExtendedCurve where
  toOrderHom := {
    toFun := fun t => if t < 2 then 0 else ramp t
    monotone' := by
      intro s t hst
      by_cases hs : s < 2
      · simp only [ite_eq_left hs]
        exact zero_le
      · simp only [ite_eq_right hs, ite_eq_right (not_lt.mpr ((le_of_not_gt hs).trans hst))]
        exact ramp.toOrderHom.monotone hst }
  zero_of_neg ht := ite_eq_left (ht.trans (by norm_num))

private theorem buffered_apply (t : ℝ) : buffered t = if t < 2 then 0 else ramp t := rfl

-- Zero through time two and infinite afterwards: the endpoint is included.
private noncomputable def burstDelay : ExtendedCurve where
  toOrderHom := {
    toFun := fun t => if t ≤ 2 then 0 else ⊤
    monotone' := by
      intro s t hst
      by_cases hs : s ≤ 2
      · simp only [ite_eq_left hs]
        exact zero_le
      · have ht : ¬t ≤ 2 := fun h => hs (hst.trans h)
        simp [hs, ht] }
  zero_of_neg ht := ite_eq_left (ht.le.trans (by norm_num))

private theorem burstDelay_apply (t : ℝ) : burstDelay t = if t ≤ 2 then 0 else ⊤ := rfl

private theorem burstDelay_zero : burstDelay 0 = 0 := by norm_num [burstDelay_apply]

private theorem buffer_pair : ramp.IsCumulativePair buffered := by
  refine ⟨⟨ramp_finite, by simp [ramp_apply]⟩, ⟨?_, by norm_num [buffered_apply]⟩, ?_⟩
  · intro t
    rw [buffered_apply]
    split
    · simp
    · exact ramp_finite _
  · intro t
    rw [buffered_apply]
    split <;> simp

private theorem ramp_arrival : ramp.IsArrivalFor ramp := by
  intro s t hs _
  simpa only [ramp_apply, ENNReal.ofReal_sub t hs] using (le_rfl : ramp (t - s) ≤ _)

private theorem buffer_service : burstDelay.IsServiceFor ramp buffered := by
  refine ⟨burstDelay_zero, fun t ht => ?_⟩
  rw [buffered_apply]
  split
  · rename_i h
    simpa [burstDelay_apply, h.le, ramp_apply] using (conv_le ramp burstDelay ht le_rfl)
  · simpa [burstDelay_zero] using (conv_le ramp burstDelay (s := 0) le_rfl ht)

-- The input's rate-one curve cannot bound the output window [1,2] (size 2).
example : ¬ramp.IsArrivalFor buffered := by
  intro h
  have hh := h 1 2 (by norm_num) (by norm_num)
  norm_num [buffered_apply, ramp_apply] at hh

-- The deconvolved arrival curve does bound the output, with the shift-two
-- term giving the exact value three at duration one despite infinite service
-- values at all larger shifts.
example : (outputArrivalCurve ramp burstDelay ramp_finite).IsArrivalFor buffered :=
  outputArrivalCurve_isArrivalFor buffer_pair ramp_finite ramp_arrival buffer_service

example : outputArrivalCurve ramp burstDelay ramp_finite 1 = 3 := by
  rw [outputArrivalCurve_apply ramp_finite burstDelay_zero (by norm_num : 0 ≤ (1 : ℝ))]
  apply le_antisymm
  · apply iSup_le
    intro u
    by_cases hu : (u : ℝ) ≤ 2
    · rw [burstDelay_apply, ite_eq_left hu, tsub_zero, ramp_apply]
      simpa only [ENNReal.ofReal_ofNat] using
        (ENNReal.ofReal_le_ofReal (show 1 + (u : ℝ) ≤ 3 by linarith))
    · simp [burstDelay_apply, hu]
  · have h := le_iSup (fun u : ℝ≥0 => ramp (1 + u) - burstDelay u) (2 : ℝ≥0)
    norm_num [ramp_apply, burstDelay_apply] at h
    exact h

private noncomputable def zeroCurve : ExtendedCurve := ofNNReal (fun _ => 0) monotone_const

private theorem zero_apply (t : ℝ) : zeroCurve t = 0 := by
  by_cases ht : 0 ≤ t
  · exact ofNNReal_apply (fun _ => 0) monotone_const ⟨t, ht⟩
  · exact zeroCurve.zero_of_neg (lt_of_not_ge ht)

-- Pointwise finite input arrival values do not guarantee a finite supremum.
example : outputArrivalCurve ramp zeroCurve ramp_finite 0 = ⊤ := by
  rw [outputArrivalCurve_apply ramp_finite (zero_apply _) le_rfl]
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro u
  simpa [zero_apply, ramp_apply] using
    (le_iSup (fun v : ℝ≥0 => ramp (0 + v) - zeroCurve v) u)

-- Without D ≤ R, even a legitimate service lower bound allows spurious data.
private theorem zero_finite : zeroCurve.IsFinite := by
  intro t
  rw [zero_apply]
  exact (ENNReal.coe_ne_top : ((0 : ℝ≥0) : ℝ≥0∞) ≠ ⊤)

example : zeroCurve.IsArrivalFor zeroCurve ∧ zeroCurve.IsServiceFor zeroCurve ramp ∧
    ¬(outputArrivalCurve zeroCurve zeroCurve zero_finite).IsArrivalFor ramp := by
  refine ⟨?_, ⟨zero_apply _, ?_⟩, ?_⟩
  · intro s t _ _
    simp [zero_apply]
  · intro t ht
    exact (conv_le zeroCurve zeroCurve (s := 0) le_rfl ht).trans (by simp [zero_apply])
  · intro h
    have hh := h 0 1 le_rfl (by norm_num)
    rw [sub_zero, outputArrivalCurve_apply zero_finite (zero_apply _) (by norm_num)] at hh
    norm_num [ramp_apply, zero_apply] at hh

private noncomputable def jump : ExtendedCurve where
  toOrderHom := {
    toFun := fun t => if t < 1 then 0 else 1
    monotone' := by
      intro s t hst
      by_cases hs : s < 1
      · simp only [ite_eq_left hs]
        exact zero_le
      · have ht : ¬t < 1 := fun h => hs (hst.trans_lt h)
        simp [hs, ht] }
  zero_of_neg ht := ite_eq_left (ht.trans (by norm_num))

private theorem jump_apply (t : ℝ) : jump t = if t < 1 then 0 else 1 := rfl

private theorem jump_left_one : jump.leftValue 1 = 0 := by
  apply le_antisymm _ zero_le
  apply iSup_le
  intro s
  have hs : (s : ℝ) < 1 := s.2
  rw [jump_apply, ite_eq_left hs]

-- No ordinary split attains the infimum for a right-continuous input jump.
-- The input's left value at one does attain it with continuous service.
example : jump.conv ramp 1 = 0 ∧ jump.leftValue 1 = 0 ∧
    (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < jump x + ramp (1 - x)) := by
  refine ⟨le_antisymm ?_ zero_le, jump_left_one, ?_⟩
  · have h := conv_le_leftValue_add (R := jump) (β := ramp)
      (by norm_num [jump_apply]) ENNReal.continuous_ofReal
      (x := 1) (t := 1) ⟨by norm_num, le_rfl⟩
    simpa [jump_left_one, ramp_apply] using h
  · intro x hx
    rcases lt_or_eq_of_le hx.2 with h | rfl
    · simp only [jump_apply, ite_eq_left h, zero_add, ramp_apply]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr h)
    · norm_num [jump_apply, ramp_apply]

end Cslib.Algorithms.Networking.NetworkCalculus
