/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.KLUCB.Policy

/-!
# KL-UCB policy tests

* The index with mean `0` and one sample, where `d(0, q) = -log(1 - q)`: the threshold `1/2` for
  the budget `log 2` is included (a tie at the threshold) and `3/4` is excluded; `3/4` is included
  for the budget `log 4`; the index is attained, so it is not `1`, and it is below `1` whatever the
  budget.
* The endpoints: mean `1`; no sample; a negative budget, for which the index is the mean.
* Successes read off a history count only the rewards equal to `1`, and their rate.
* An A/B run on constant Bernoulli stacks, arm `0` always succeeding and arm `1` always failing:
  the first two rounds play arms `0` and `1` with rewards `1` and `0`; the success rates are then
  `1` and `0`; and the third round plays arm `0`, whose index `1` is the larger.
* A tie between the indices of two arms is broken toward the least arm.
* Measurability of the success counts and of the arm; the kernels are point masses; and for every
  Bernoulli bandit with two arms, the expected number of plays of arm `0` in the first two rounds
  under the canonical law is `1`.
-/

namespace CSLibExtTest.MachineLearning.KLUCB

open MeasureTheory ProbabilityTheory Finset
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.KLUCB MathlibExt.InformationTheory
open scoped ENNReal

/-! ## The index -/

/-- The success probability `1/2`. -/
noncomputable def half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The success probability `3/4`. -/
noncomputable def threeQuarters : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

theorem zero_le_half : (0 : unitInterval) ≤ half := Subtype.coe_le_coe.1 (by norm_num [half])

theorem zero_le_threeQuarters : (0 : unitInterval) ≤ threeQuarters :=
  Subtype.coe_le_coe.1 (by norm_num [threeQuarters])

theorem zero_ne_one' : (0 : unitInterval) ≠ 1 :=
  fun h ↦ absurd (congrArg Subtype.val h) (by norm_num)

/-- `d(0, 1/2) = log 2`. -/
theorem binaryRelativeEntropy_zero_half :
    binaryRelativeEntropy 0 half = ENNReal.ofReal (Real.log 2) := by
  rw [binaryRelativeEntropy_eq_ofReal 0 half (fun _ ↦ rfl)
    (fun h ↦ absurd (congrArg Subtype.val h) (by norm_num [half]))]
  congr 1
  norm_num [half]

/-- `d(0, 3/4) = log 4`. -/
theorem binaryRelativeEntropy_zero_threeQuarters :
    binaryRelativeEntropy 0 threeQuarters = ENNReal.ofReal (Real.log 4) := by
  rw [binaryRelativeEntropy_eq_ofReal 0 threeQuarters (fun _ ↦ rfl)
    (fun h ↦ absurd (congrArg Subtype.val h) (by norm_num [threeQuarters]))]
  congr 1
  norm_num [threeQuarters]

theorem log_two_lt_log_four : Real.log 2 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)

/-- `le_klIndex_of`: a tie at the threshold is included. With mean `0`, one sample and budget
`log 2`, the point `1/2`, where `d(0, 1/2) = log 2`, is at most the index. -/
example : half ≤ klIndex 0 1 (Real.log 2) :=
  le_klIndex_of (by rw [binaryRelativeEntropy_zero_half, Nat.cast_one, one_mul])

/-- `le_klIndex_iff`, both directions: `3/4` is at most the index for the budget `log 4`, and not
for the budget `log 2`. -/
example : threeQuarters ≤ klIndex 0 1 (Real.log 4) ∧
    ¬ threeQuarters ≤ klIndex 0 1 (Real.log 2) := by
  refine ⟨(le_klIndex_iff zero_le_threeQuarters).2 ?_, fun h ↦ ?_⟩
  · rw [binaryRelativeEntropy_zero_threeQuarters, Nat.cast_one, one_mul]
  · have h' := (le_klIndex_iff zero_le_threeQuarters).1 h
    rw [binaryRelativeEntropy_zero_threeQuarters, Nat.cast_one, one_mul,
      ENNReal.ofReal_le_ofReal_iff (Real.log_nonneg (by norm_num))] at h'
    exact absurd h' (not_le.2 log_two_lt_log_four)

/-- `klIndex_lt_iff`: above the threshold, `d(0, 3/4) = log 4 > log 2`, so the index for the budget
`log 2` is below `3/4`. -/
example : klIndex 0 1 (Real.log 2) < threeQuarters := by
  refine (klIndex_lt_iff zero_le_threeQuarters).2 ?_
  rw [binaryRelativeEntropy_zero_threeQuarters, Nat.cast_one, one_mul,
    ENNReal.ofReal_lt_ofReal_iff (Real.log_pos (by norm_num))]
  exact log_two_lt_log_four

/-- `mul_binaryRelativeEntropy_klIndex_le`: the index is attained, so with mean `0`, one sample
and budget `log 2` it is not `1`, where `d(0, 1) = ∞`. -/
example : klIndex 0 1 (Real.log 2) ≠ 1 := fun h ↦ by
  have hatt := mul_binaryRelativeEntropy_klIndex_le 0 1 (Real.log 2)
  rw [h, Nat.cast_one, one_mul,
    (binaryRelativeEntropy_eq_top_iff 0 1).2 (Or.inr ⟨rfl, zero_ne_one'⟩)] at hatt
  exact absurd hatt (not_le.2 ENNReal.ofReal_lt_top)

/-- `klIndex_lt_one`: with mean `0` and one sample, the index is below `1` whatever the budget. -/
example (b : ℝ) : klIndex 0 1 b < 1 := klIndex_lt_one b zero_ne_one' one_ne_zero

/-- `klIndex_one`: after five successes in five samples the index is `1`. -/
example : klIndex (ofCounts 5 5) 5 (Real.log 2) = 1 := by
  have h : ofCounts 5 5 = 1 := Subtype.ext (by simp [ofCounts])
  rw [h, klIndex_one]

/-- `klIndex_zero_samples`: with no sample the index is `1`, even for a negative budget. -/
example : klIndex half 0 (-1) = 1 := klIndex_zero_samples half (-1)

/-- `le_klIndex` and `klIndex_le_of_forall`: with one sample and a negative budget, only the mean
itself is within the budget, and the index is the mean `1/2`. -/
example : klIndex half 1 (-1) = half := by
  refine le_antisymm (klIndex_le_of_forall fun q hq ↦ ?_) (le_klIndex half 1 (-1))
  rw [Nat.cast_one, one_mul, ENNReal.ofReal_of_nonpos (by norm_num), nonpos_iff_eq_zero,
    binaryRelativeEntropy_eq_zero_iff] at hq
  exact hq.symm.le

/-! ## Counts read off a history -/

/-- Two rounds of arm `0`, with rewards `1` and `1/2`. -/
noncomputable def h2 : History 2 2 :=
  Fin.snoc (Fin.snoc (default : History 2 0) ((0 : Fin 2), (1 : ℝ))) ((0 : Fin 2), (1 / 2 : ℝ))

/-- `historyHits_snoc`: only the reward `1` is a success. -/
theorem counts_h2 : historyHits 0 h2 = 1 ∧ pullCount 0 h2 = 2 ∧ historyHits 1 h2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [h2, historyHits_snoc]
    norm_num [historyHits]
  · simp only [h2, pullCount_snoc]
    simp [pullCount]
  · simp only [h2, historyHits_snoc]
    simp [historyHits]

/-- `historyHits_le_pullCount`: the rate of arm `0` is the fraction `1/2` of its rewards equal to
`1`. -/
example : (historyRate 0 h2 : ℝ) = 1 / 2 := by
  rw [historyRate, coe_ofCounts (historyHits_le_pullCount 0 h2), counts_h2.1, counts_h2.2.1]
  norm_num

/-- `measurable_historyHits`: the event that arm `0` has exactly one success in three rounds is
measurable. -/
example : MeasurableSet {h : History 2 3 | historyHits 0 h = 1} :=
  measurable_historyHits 0 (measurableSet_singleton 1)

/-! ## An A/B run on Bernoulli stacks -/

/-- Constant Bernoulli stacks: every reward of arm `0` is `1`, every reward of arm `1` is `0`. -/
noncomputable def xAB : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else 0

/-- `klRun_succ`: the first round plays arm `0` and receives reward `1`. -/
example : klRun xAB 1 (Fin.last 0) = (0, 1) := by
  rw [klRun_succ, Fin.snoc_last, klArm_klRun_of_lt xAB (by norm_num : 0 < 2)]
  simp [xAB]

/-- `klArm_klRun_of_lt`: the second round plays arm `1`. -/
example : klArm (klRun xAB 1) = 1 := klArm_klRun_of_lt xAB (by norm_num : 1 < 2)

/-- `pullCount_klRun_of_le`: after two rounds each arm has been played once. -/
theorem pullCount_klRun_xAB_two (i : Fin 2) : pullCount i (klRun xAB 2) = 1 := by
  rw [pullCount_klRun_of_le xAB i 2 le_rfl, ite_eq_left i.isLt]

/-- `historyHits_detRun`: after two rounds arm `0` has one success and arm `1` none. -/
example : historyHits 0 (klRun xAB 2) = 1 ∧ historyHits 1 (klRun xAB 2) = 0 := by
  rw [klRun, historyHits_detRun, historyHits_detRun, ← klRun, pullCount_klRun_xAB_two,
    pullCount_klRun_xAB_two]
  simp [stackHits, xAB]

/-- `historyRate_detRun`: after two rounds the success rates are `1` and `0`. -/
theorem historyRate_klRun_xAB_two :
    historyRate 0 (klRun xAB 2) = 1 ∧ historyRate 1 (klRun xAB 2) = 0 := by
  rw [klRun, historyRate_detRun, historyRate_detRun, ← klRun, pullCount_klRun_xAB_two,
    pullCount_klRun_xAB_two]
  constructor <;> exact Subtype.ext (by simp [stackRate, stackHits, ofCounts, xAB])

/- If the index of arm `0` after two rounds is at most that of the arm played, the arm played is
arm `0`: its index is `1` and that of arm `1` is below `1`. -/
theorem klArm_xAB_eq_zero_of
    (hle : klIndex (historyRate 0 (klRun xAB 2)) (pullCount 0 (klRun xAB 2)) (budget (2 + 1)) ≤
      klIndex (historyRate (klArm (klRun xAB 2)) (klRun xAB 2))
        (pullCount (klArm (klRun xAB 2)) (klRun xAB 2)) (budget (2 + 1))) :
    klArm (klRun xAB 2) = 0 := by
  have key : ∀ a : Fin 2, klArm (klRun xAB 2) = a → a = 0 := Fin.forall_fin_two.2
    ⟨fun _ ↦ rfl, fun ha ↦ by
      rw [ha, historyRate_klRun_xAB_two.1, historyRate_klRun_xAB_two.2, pullCount_klRun_xAB_two,
        pullCount_klRun_xAB_two, klIndex_one] at hle
      exact absurd hle (not_le.2 (klIndex_lt_one _ zero_ne_one' one_ne_zero))⟩
  exact key _ rfl

/-- `klIndex_le_klArm_of_le`: the third round plays arm `0`, the arm of index `1`. -/
example : klArm (klRun xAB 2) = 0 :=
  klArm_xAB_eq_zero_of (klIndex_le_klArm_of_le (klRun xAB 2) le_rfl 0)

/-- `klIndex_le_klArm` and `one_le_pullCount_klRun`: the same, from the plays of every arm. -/
example : klArm (klRun xAB 2) = 0 :=
  klArm_xAB_eq_zero_of (klIndex_le_klArm (klRun xAB 2)
    (fun i ↦ one_le_pullCount_klRun xAB i le_rfl) 0)

/-! ## Ties and the first rounds -/

/-- `klArm_of_lt`: after the empty history of three arms, arm `0` is played. -/
example : klArm (default : History 3 0) = 0 := by
  rw [klArm_of_lt _ (by norm_num)]
  rfl

/-- Two rounds, arm `0` then arm `1`, both with reward `1`. -/
noncomputable def hTie : History 2 2 :=
  Fin.snoc (Fin.snoc (default : History 2 0) ((0 : Fin 2), (1 : ℝ))) ((1 : Fin 2), (1 : ℝ))

theorem counts_hTie (i : Fin 2) : pullCount i hTie = 1 ∧ historyHits i hTie = 1 := by
  fin_cases i <;> simp only [hTie, pullCount_snoc, historyHits_snoc] <;>
    simp [pullCount, historyHits]

/-- `klArm_of_le`: a tie between the indices of the two arms is broken toward arm `0`. -/
example : klArm hTie = 0 := by
  have hv : ∀ i : Fin 2, klIndex (historyRate i hTie) (pullCount i hTie) (budget (2 + 1)) =
      klIndex (ofCounts 1 1) 1 (budget (2 + 1)) := fun i ↦ by
    rw [historyRate, (counts_hTie i).1, (counts_hTie i).2]
  have hm : (List.finRange 2).argmax (fun i ↦
      klIndex (historyRate i hTie) (pullCount i hTie) (budget (2 + 1))) = some 0 := by
    refine List.argmax_eq_some_iff.2 ⟨List.mem_finRange 0,
      fun a _ ↦ ((hv a).trans (hv 0).symm).le, fun a _ _ ↦ ?_⟩
    rw [List.idxOf_finRange, List.idxOf_finRange, Fin.val_zero]
    exact Nat.zero_le _
  rw [klArm_of_le hTie le_rfl, hm, Option.getD_some]

/-! ## The policy -/

/-- `measurable_klArm`: the event that arm `0` is played after three rounds is measurable. -/
example : MeasurableSet {h : History 2 3 | klArm h = 0} :=
  measurable_klArm 3 (measurableSet_singleton 0)

/-- `klucb_kernel`: after the two first rounds of the A/B run, the kernel is the point mass at
arm `0`. -/
example : (klucb (k := 2)).kernel 2 (klRun xAB 2) = Measure.dirac 0 := by
  rw [klucb_kernel, Kernel.deterministic_apply,
    klArm_xAB_eq_zero_of (klIndex_le_klArm_of_le (klRun xAB 2) le_rfl 0)]

/-- For every Bernoulli bandit with two arms, the expected number of plays of arm `0` in the first
two rounds under the canonical law is `1`. -/
example (p : Fin 2 → unitInterval) :
    ∫ h, (pullCount 0 h : ℝ) ∂canonicalLaw (bernoulliBandit p) klucb 2 = 1 := by
  rw [integral_canonicalLaw_eq_integral_detRun (bernoulliBandit p) klucb
    (fun t ↦ measurable_klArm t) (fun _ ↦ rfl) 2 (g := fun h ↦ (pullCount 0 h : ℝ))
    ((measurable_of_countable Nat.cast).comp (measurable_pullCount 0))]
  have h : ∀ x : ℕ → Fin 2 → ℝ, (pullCount 0 (detRun (fun _ h ↦ klArm h) x 2) : ℝ) = 1 :=
    fun x ↦ by
      rw [← klRun, pullCount_klRun_of_le x 0 2 le_rfl]
      simp
  simp only [h, integral_const, probReal_univ, smul_eq_mul, mul_one]

end CSLibExtTest.MachineLearning.KLUCB
