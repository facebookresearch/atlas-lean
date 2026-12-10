/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.KLUCB.LaiRobbins
import MathlibExt.InformationTheory.BinaryRelativeEntropyOrder

/-!
# The Lai–Robbins lower bound for interior Bernoulli arms: tests

* `bernoulliClass`: the law paying `1` with probability `1/2` lies in the class, while the point
  mass at `0` does not.
* `dInf_bernoulliClass_le`, `dInf_bernoulliClass`: at the level `1/2`, `d_inf` is `d(1/4, 1/2)`
  for the law of mean `1/4`, a positive finite value, and `0` for the law of mean `1/2`.
* `isConsistent_of_eventually_le`: the policy that always pulls the only arm of a one-armed bandit
  is consistent over the interior Bernoulli class.
* `tendsto_div_log_of_eventually_le`: for that policy on the one-armed bandit of success
  probability `1/2`, the regret divided by `log n` tends to `0`.

The lower bounds `le_liminf_div_log_of_isConsistent` and `eventually_le_of_isConsistent` have
positive content only with a suboptimal arm, so their concrete tests need a policy proved
consistent over the class on several arms; they are not in this file.
-/

namespace CSLibExtTest.MachineLearning.KLUCB.LaiRobbins

open MeasureTheory ProbabilityTheory Filter Finset Topology
open scoped ENNReal
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.KLUCB
open MathlibExt.InformationTheory (binaryRelativeEntropy)

/-- The success probability `1/2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The success probability `1/4`. -/
noncomputable def quarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩

theorem half_mem : half ∈ Set.Ioo (0 : unitInterval) 1 :=
  ⟨show (0 : ℝ) < 1 / 2 by norm_num, show (1 / 2 : ℝ) < 1 by norm_num⟩

theorem quarter_lt_half : quarter < half := show (1 / 4 : ℝ) < 1 / 2 by norm_num

/-- The law paying `1` with probability `1/2` lies in the class. -/
example : bernoulliMeasure (1 : ℝ) 0 half ∈ bernoulliClass := ⟨half, half_mem, rfl⟩

/-- The point mass at `0`, of success probability `0`, does not. -/
example : bernoulliMeasure (1 : ℝ) 0 0 ∉ bernoulliClass := by
  rintro ⟨q, hq, h⟩
  have h1 : (bernoulliMeasure (1 : ℝ) 0 q).real {1} = q :=
    bernoulliMeasure_real_apply_of_mem_of_notMem q (measurableSet_singleton 1) rfl (by norm_num)
  have h0 : (bernoulliMeasure (1 : ℝ) 0 (0 : unitInterval)).real {1} = (0 : unitInterval) :=
    bernoulliMeasure_real_apply_of_mem_of_notMem 0 (measurableSet_singleton 1) rfl (by norm_num)
  have hq0 : (q : ℝ) = 0 := by
    have h' := congrArg (fun P : Measure ℝ ↦ P.real {1}) h
    simp only at h'
    rw [h1, h0] at h'
    simpa using h'
  exact (show (0 : ℝ) < q from hq.1).ne' hq0

/-- `d_inf` of the law of mean `1/4` at the level `1/2` is at most `d(1/4, 1/2)`, a finite value. -/
example : dInf (bernoulliMeasure (1 : ℝ) 0 quarter) half bernoulliClass ≤
      binaryRelativeEntropy quarter half ∧ binaryRelativeEntropy quarter half ≠ ⊤ :=
  ⟨dInf_bernoulliClass_le half_mem.1 half_mem.2,
    MathlibExt.InformationTheory.binaryRelativeEntropy_ne_top_of_le quarter_lt_half.le
      half_mem.2.ne⟩

/-- `d_inf` of the law of mean `1/4` at the level `1/2` is exactly `d(1/4, 1/2)`, which is
positive. -/
example : dInf (bernoulliMeasure (1 : ℝ) 0 quarter) half bernoulliClass =
      binaryRelativeEntropy quarter half ∧ binaryRelativeEntropy quarter half ≠ 0 := by
  refine ⟨dInf_bernoulliClass quarter_lt_half.le half_mem.1 half_mem.2, ?_⟩
  rw [Ne, MathlibExt.InformationTheory.binaryRelativeEntropy_eq_zero_iff]
  exact quarter_lt_half.ne

/-- At the level of its own mean, `d_inf` of the law of mean `1/2` is `d(1/2, 1/2) = 0`. -/
example : dInf (bernoulliMeasure (1 : ℝ) 0 half) half bernoulliClass = 0 := by
  rw [dInf_bernoulliClass le_rfl half_mem.1 half_mem.2,
    MathlibExt.InformationTheory.binaryRelativeEntropy_eq_zero_iff]

/-- The policy that always pulls the only arm of a one-armed bandit. -/
noncomputable def onlyArm : Policy 1 where
  kernel _ := Kernel.const _ (Measure.dirac 0)
  isMarkovKernel_kernel _ := inferInstance

/-- A one-armed bandit has no suboptimal arm. -/
theorem not_lt_maxProb (p : Fin 1 → unitInterval) (i : Fin 1) : ¬p i < maxProb p :=
  not_lt.2 (sup'_le _ _ fun j _ ↦ (Subsingleton.elim j i) ▸ le_rfl)

/-- The policy that always pulls the only arm is consistent over the interior Bernoulli class. -/
theorem isConsistent_onlyArm : IsConsistent (fun _ ↦ bernoulliClass) onlyArm :=
  isConsistent_of_eventually_le fun p _ i hi ↦ absurd hi (not_lt_maxProb p i)

/-- On the one-armed bandit of success probability `1/2`, the regret of the policy that always
pulls the only arm, divided by `log n`, tends to `0`. -/
example : Tendsto (fun n : ℕ ↦ regret (bernoulliBandit fun _ ↦ half) onlyArm n / Real.log n)
    atTop (𝓝 0) := by
  have h := (tendsto_div_log_of_eventually_le (π := onlyArm)
    (fun p _ i hi ↦ absurd hi (not_lt_maxProb p i)) (p := fun _ ↦ half) fun _ ↦ half_mem).2.2
  rwa [filter_false_of_mem fun i _ ↦ not_lt_maxProb (fun _ ↦ half) i, sum_empty] at h

end CSLibExtTest.MachineLearning.KLUCB.LaiRobbins
