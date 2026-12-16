/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MultipleTesting.PosteriorExpectedFDR
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the posterior expected false discovery rate

* Four calls with posterior probabilities `0.99, 0.95, 0.8, 0.3` (sorted decreasingly) and
  `γ = 0.1`: the prefix rates are `1/100, 3/100, 13/150, 6/25`, so the longest controlled prefix has
  `3` calls and no `4`-call set is controlled.
* **Negative control (sorting):** in the order `0.3, 0.99, 0.95, 0.8` every nonempty prefix exceeds
  `γ`, so the prefix rule selects nothing, while the set of the last three calls is controlled; the
  maximality in `bayesFDRCount_spec` needs the calls sorted.
* A Dirac posterior: the expected false discovery proportion computed directly agrees with
  `integral_falseDiscoveryProportion`.
-/

@[expose] public section

namespace MathlibExtTest.Probability.Statistics.MultipleTesting.PosteriorExpectedFDR

open MeasureTheory Finset MathlibExt.Probability.Statistics.MultipleTesting

/-- Posterior probabilities `0.99, 0.95, 0.8, 0.3`, sorted decreasingly. -/
noncomputable def p4 : Fin 4 → ℝ := ![99 / 100, 95 / 100, 4 / 5, 3 / 10]

theorem p4_antitone : Antitone p4 := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [p4, Fin.le_def] <;> norm_num

theorem firstCalls_4_1 : firstCalls 4 1 = {0} := by decide
theorem firstCalls_4_2 : firstCalls 4 2 = {0, 1} := by decide
theorem firstCalls_4_3 : firstCalls 4 3 = {0, 1, 2} := by decide
theorem firstCalls_4_4 : firstCalls 4 4 = {0, 1, 2, 3} := by decide

example : (firstCalls 4 3).card = 3 := card_firstCalls (by norm_num)

theorem fdr_p4_3 : posteriorExpectedFDR p4 (firstCalls 4 3) = 13 / 150 := by
  rw [firstCalls_4_3]
  norm_num [posteriorExpectedFDR, p4]

theorem fdr_p4_4 : posteriorExpectedFDR p4 (firstCalls 4 4) = 6 / 25 := by
  rw [firstCalls_4_4]
  norm_num [posteriorExpectedFDR, p4]

/-- The longest prefix with posterior expected FDR at most `0.1` has three calls. -/
theorem bayesFDRCount_p4 : bayesFDRCount p4 (1 / 10) = 3 := by
  rw [bayesFDRCount, Nat.findGreatest_eq_iff]
  refine ⟨by norm_num, fun _ => by rw [fdr_p4_3]; norm_num, fun n h3 h4 => ?_⟩
  obtain rfl : n = 4 := by omega
  rw [fdr_p4_4]
  norm_num

/-- The selected prefix is controlled, and no set of four calls is. -/
example : posteriorExpectedFDR p4 (firstCalls 4 (bayesFDRCount p4 (1 / 10))) ≤ 1 / 10 :=
  (bayesFDRCount_spec p4_antitone (by norm_num)).1

example (R : Finset (Fin 4)) (hR : posteriorExpectedFDR p4 R ≤ 1 / 10) : R.card ≤ 3 :=
  bayesFDRCount_p4 ▸ (bayesFDRCount_spec p4_antitone (by norm_num)).2.1 R hR

/-- Running means are nondecreasing along the sorted order. -/
example : posteriorExpectedFDR p4 (firstCalls 4 3) ≤ posteriorExpectedFDR p4 (firstCalls 4 4) :=
  posteriorExpectedFDR_firstCalls_mono p4_antitone (by norm_num) (by norm_num) (by norm_num)

/-- The same probabilities, not sorted: `0.3, 0.99, 0.95, 0.8`. -/
noncomputable def q4 : Fin 4 → ℝ := ![3 / 10, 99 / 100, 95 / 100, 4 / 5]

/-- **Negative control.** Unsorted, every nonempty prefix exceeds `0.1`, so the prefix rule selects
no call. -/
theorem bayesFDRCount_q4 : bayesFDRCount q4 (1 / 10) = 0 := by
  rw [bayesFDRCount, Nat.findGreatest_eq_iff]
  refine ⟨by norm_num, fun h => absurd rfl h, fun n h0 h4 => ?_⟩
  interval_cases n
  · rw [firstCalls_4_1]; norm_num [posteriorExpectedFDR, q4]
  · rw [firstCalls_4_2]; norm_num [posteriorExpectedFDR, q4]
  · rw [firstCalls_4_3]; norm_num [posteriorExpectedFDR, q4]
  · rw [firstCalls_4_4]; norm_num [posteriorExpectedFDR, q4]

/-- Yet the last three calls form a controlled set of size three. -/
theorem fdr_q4_last_three : posteriorExpectedFDR q4 {1, 2, 3} ≤ 1 / 10 := by
  norm_num [posteriorExpectedFDR, q4]

/-- A Dirac posterior on `Unit` in which call `0` is false and call `1` is true. -/
def H0 : Unit → Finset (Fin 2) := fun _ => {0}

theorem measurableSet_H0 (i : Fin 2) : MeasurableSet {ω | i ∈ H0 ω} := MeasurableSet.of_discrete

/-- Directly: the false discovery proportion of reporting both calls is `1 / 2`. -/
theorem integral_fdp_direct :
    ∫ ω, falseDiscoveryProportion (H0 ω) univ ∂(Measure.dirac ()) = 1 / 2 := by
  rw [integral_dirac]
  norm_num [falseDiscoveryProportion, H0]

/-- Through `integral_falseDiscoveryProportion`: `((1 - 0) + (1 - 1)) / 2 = 1 / 2`. -/
example : ∫ ω, falseDiscoveryProportion (H0 ω) univ ∂(Measure.dirac ()) = 1 / 2 := by
  rw [integral_falseDiscoveryProportion H0 measurableSet_H0]
  norm_num [posteriorExpectedFDR, H0, Fin.sum_univ_two]

end MathlibExtTest.Probability.Statistics.MultipleTesting.PosteriorExpectedFDR
