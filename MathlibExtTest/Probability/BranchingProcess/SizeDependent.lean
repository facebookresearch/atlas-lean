/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BranchingProcess.SizeDependent

/-! Tests for the population-size-dependent branching process: events on explicit populations,
the jump law and the holding rate of the Yule process at its founding population, a jump rate
read off `holdRate_mul_jumpPMF`, and a non-vacuity witness for Cheek's assumptions: the Yule
process (each individual replaced by two offspring at rate `1`, Cheek's Example 2.6 of
exponential growth) sampled at the deterministic times `κ + 1`. -/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace MathlibExtTest.Probability.BranchingProcess.SizeDependent

open ProbabilityTheory.SizeDependentBranching

/-- The children of `[0]` when it is replaced by two offspring. -/
example : children [0] 2 = {[0, 0], [0, 1]} := by decide

/-- A death removes the individual. -/
example : replace {[0], [1]} [1] 0 = {[0]} := by decide

/-- A birth of two offspring replaces `[0]` by `[0, 0]` and `[0, 1]`. -/
example : replace {[0], [1]} [0] 2 = {[1], [0, 0], [0, 1]} := by decide

/-- The rates of the Yule process: every individual is replaced by two offspring at rate `1`. -/
noncomputable def yule : ℕ → ℝ≥0 := fun i ↦ if i = 2 then 1 else 0

theorem eventRate_yule : eventRate yule = 1 := by
  rw [eventRate, tsum_eq_single 2 (fun j hj ↦ by simp [yule, hj])]
  simp [yule]

theorem isActive_yule_root : IsActive (fun _ ↦ yule) {[]} := by
  refine ⟨Finset.singleton_nonempty _, ?_, ?_⟩ <;> simp [eventRate_yule]

/-- At the founding population the Yule process waits for an exponential time of rate `1`. -/
example : holdRate (fun _ ↦ yule) {[]} = 1 := by
  rw [holdRate_of_isActive isActive_yule_root, eventRate_yule]
  simp

/-- From the founding population the only event is the birth of the two children of the root. -/
example : jumpPMF (fun _ ↦ yule) {[]} = PMF.pure {[0], [1]} := by
  ext B
  have h := holdRate_mul_jumpPMF isActive_yule_root B
  rw [holdRate_of_isActive isActive_yule_root, eventRate_yule] at h
  simp only [Finset.card_singleton, Nat.cast_one, ENNReal.toReal_one, mul_one,
    ENNReal.ofReal_one, one_mul, Finset.sum_singleton] at h
  rw [h, tsum_eq_single 2 (fun j hj ↦ by simp [yule, hj]), PMF.pure_apply]
  have : replace {[]} [] 2 = {[0], [1]} := by decide
  simp [yule, this]

/-- The growth rate of the Yule process is `1`. -/
theorem growthRate_yule : growthRate yule = 1 := by
  rw [growthRate, tsum_eq_single 2 (fun j hj ↦ by simp [yule, hj])]
  norm_num [yule]

/-- **Non-vacuity of Cheek's assumptions**: the Yule process, for every `κ`, with the
deterministic sampling times `κ + 1` and intrinsic rates `yule`, satisfies
`IsGeneralizedLogistic`. -/
theorem isGeneralizedLogistic_yule :
    IsGeneralizedLogistic (fun _ _ ↦ yule) yule (fun κ _ ↦ (κ + 1 : ℝ≥0)) where
  secondMoment := by
    refine ⟨4, by simp, fun κ n _ ↦ ?_⟩
    rw [tsum_eq_single 2 (fun j hj ↦ by simp [yule, hj])]
    norm_num [yule]
  growthRate_pos := by rw [growthRate_yule]; exact one_pos
  localRates := by
    refine ⟨id, tendsto_id, ?_⟩
    simp
  pos κ _ := by positivity
  isStoppingTime κ t := MeasurableSet.const _
  tendsto_atTop t := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop ⌈(t : ℝ)⌉₊] with κ hκ
    have : ¬ ((κ : ℝ≥0) + 1 ≤ t) := by
      intro h
      have h1 : (t : ℝ) ≤ ⌈(t : ℝ)⌉₊ := Nat.le_ceil _
      have h2 : (⌈(t : ℝ)⌉₊ : ℝ) + 1 ≤ κ := by exact_mod_cast hκ
      have h3 : (κ : ℝ) + 1 ≤ t := by exact_mod_cast h
      linarith
    simp [this]
  superlinear := by
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, ?_⟩
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun κ ↦ ?_)
    have : {ω : Steps | ∀ t ≤ (κ + 1 : ℝ≥0), size (fun _ ↦ yule) ω t ≠ 0 →
        1 / (size (fun _ ↦ yule) ω t : ℝ) ^ (1 / 2 : ℝ) ≤ growthRate yule} = Set.univ := by
      refine Set.eq_univ_of_forall fun ω t _ hN ↦ ?_
      rw [growthRate_yule]
      have hN1 : (1 : ℝ) ≤ size (fun _ ↦ yule) ω t := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 hN
      have : (1 : ℝ) ≤ (size (fun _ ↦ yule) ω t : ℝ) ^ (1 / 2 : ℝ) :=
        Real.one_le_rpow hN1 (by norm_num)
      rw [div_le_one (by linarith)]
      exact this
    simp only [this, measure_univ]

end MathlibExtTest.Probability.BranchingProcess.SizeDependent
