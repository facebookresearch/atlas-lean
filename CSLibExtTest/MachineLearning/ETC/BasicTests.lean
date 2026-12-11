/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.ETC.Basic

/-!
# Explore-then-commit tests

* Exploration: with `3` arms and `m = 2`, the rounds `1, …, 6` play the arms `1, 2, 0, 1, 2, 0`
  after every history, and the first kernel of `etc 2` is the point mass at arm `1`.
* Commitment reads only the first `m k` rounds of the history: with `2` arms and `m = 1`, after
  the rounds `(0, 0), (1, 5), (0, 100)` the arm chosen is `1`.
* Ties go to the least arm: with `3` arms and `m = 1`, after the rounds `(1, 2), (2, 2), (0, 1)`
  the arms `1` and `2` tie for the largest mean and `etc 1` plays arm `1`; on constant stacks all
  the means tie and the run commits to arm `0`.
* On stacks where arm `1` always pays `1` and arm `0` pays `0`, with `m = 1`, the run explores
  arm `1` then arm `0` and plays arm `1` in every later round: arm `0` is played once and arm `1`
  `n - 1` times in `n ≥ 2` rounds, and the pull-count bound gives `T_0(n) ≤ 1`. With `m = 0` the
  run plays arm `0` in every round.
* On the stacks whose first entries favour arm `0` while every later entry of arm `1` is `5`,
  with `m = 1`, the run commits to arm `0`: the commitment reads only the first `m` entries.
* The reward-stack law of `etc m` is the image of the law of the stacks under the run of
  `etcArm m`, and under the canonical law of `etc m` every arm is played exactly `m` times in
  expectation in the first `m k` rounds, whatever the bandit.

Each public statement of `CSLibExt.MachineLearning.ETC.Basic` is instantiated on a fixed history
or fixed stacks: `etcArm_of_lt` on `etcTwoRounds` (exploration), `etcArm_of_le` on
`etcThreeRounds` and `etcTieRounds` (commitment), `measurable_etcArm` on the set of histories of
two rounds after which arm `0` is chosen, `etc_kernel` on the empty history and on `etcTieRounds`,
`pullCount_detRun_etcArm_of_le` and `pullCount_detRun_etcArm_le_of_le` on `onePays` and
`etcArmIndex` before commitment, `pullCount_detRun_etcArm_mul`, `etcArm_detRun_of_mul_le`,
`empMean_le_of_etcArm_detRun_eq`, `pullCount_detRun_etcArm` and both branches of
`pullCount_detRun_etcArm_le` on `etcFirstEntries` and `onePays` after commitment.
-/

namespace CSLibExtTest.MachineLearning.ETC

open MeasureTheory ProbabilityTheory Finset
open Cslib.MachineLearning.Bandit Cslib.MachineLearning.UCB Cslib.MachineLearning.ETC

/-- The first maximizer of `v` in the list `0, 1, …, k - 1` is an arm `j` at which `v` is largest
and at no smaller arm. -/
theorem getD_argmax_finRange_eq_of {k : ℕ} [NeZero k] (v : Fin k → ℝ) (j : Fin k)
    (h1 : ∀ a, v a ≤ v j) (h2 : ∀ a, v j ≤ v a → j ≤ a) :
    ((List.finRange k).argmax v).getD 0 = j := by
  rw [List.argmax_eq_some_iff.mpr ⟨List.mem_finRange j, fun a _ ↦ h1 a,
    fun a _ ha ↦ by rw [List.idxOf_finRange, List.idxOf_finRange]; exact h2 a ha⟩,
    Option.getD_some]

/-! ## Exploration -/

section Exploration

/-- With `3` arms and `m = 2`, the first six rounds play the arms `1, 2, 0, 1, 2, 0`, whatever the
history. -/
example (h0 : History 3 0) (h1 : History 3 1) (h2 : History 3 2) (h3 : History 3 3)
    (h4 : History 3 4) (h5 : History 3 5) :
    [etcArm 2 h0, etcArm 2 h1, etcArm 2 h2, etcArm 2 h3, etcArm 2 h4, etcArm 2 h5] =
      [1, 2, 0, 1, 2, 0] := by
  rw [etcArm_of_lt 2 h0 (by norm_num), etcArm_of_lt 2 h1 (by norm_num),
    etcArm_of_lt 2 h2 (by norm_num), etcArm_of_lt 2 h3 (by norm_num),
    etcArm_of_lt 2 h4 (by norm_num), etcArm_of_lt 2 h5 (by norm_num)]
  decide

/-- The first kernel of `etc 2` with `3` arms, at the empty history, is the point mass at arm
`1`. -/
example : (etc (k := 3) 2).kernel 0 default = Measure.dirac 1 := by
  rw [etc_kernel, Kernel.deterministic_apply, etcArm_of_lt 2 _ (show 0 < 2 * 3 by norm_num)]
  rfl

/-- The arm chosen is a measurable function of the history. -/
example : Measurable (etcArm 2 : History 3 7 → Fin 3) := measurable_etcArm 2 7

/-- So the set of histories of two rounds after which `etcArm 1` chooses arm `0` is measurable. -/
example : MeasurableSet ((etcArm 1 : History 2 2 → Fin 2) ⁻¹' {0}) :=
  measurable_etcArm 1 2 (measurableSet_singleton 0)

end Exploration

/-! ## Commitment -/

section Commitment

/-- The history of two rounds `(0, 0), (1, 5)` with two arms. -/
noncomputable def etcTwoRounds : History 2 2 := ![(0, 0), (1, 5)]

/-- The history of three rounds `(0, 0), (1, 5), (0, 100)`. -/
noncomputable def etcThreeRounds : History 2 3 := Fin.snoc etcTwoRounds (0, 100)

theorem pullCount_etcTwoRounds (i : Fin 2) : pullCount i etcTwoRounds = 1 := by
  rw [pullCount_eq_sum, Fin.sum_univ_two]
  fin_cases i <;> simp [etcTwoRounds]

theorem rewardSum_etcTwoRounds (i : Fin 2) : rewardSum i etcTwoRounds = if i = 1 then 5 else 0 := by
  fin_cases i <;> simp [rewardSum, Fin.sum_univ_two, etcTwoRounds]

/-- After it, explore-then-commit with `m = 2` is still exploring (`2 < 2 · 2`) and plays arm
`(2 + 1) mod 2 = 1`. -/
example : etcArm 2 etcTwoRounds = 1 := by
  rw [etcArm_of_lt 2 etcTwoRounds (by norm_num)]
  decide

/-- After it, explore-then-commit with `m = 1` compares the means `0` and `5` of the first two
rounds and chooses arm `1`, although arm `0` received `100` in the third round. -/
example : etcArm 1 etcThreeRounds = 1 := by
  rw [etcArm_of_le 1 etcThreeRounds (by norm_num)]
  change ((List.finRange 2).argmax fun i ↦ rewardSum i (Fin.take 2 (by norm_num) etcThreeRounds) /
    pullCount i (Fin.take 2 (by norm_num) etcThreeRounds)).getD 0 = 1
  have ht : Fin.take 2 (by norm_num) etcThreeRounds = etcTwoRounds := by
    rw [etcThreeRounds, ← Fin.take_init 2 le_rfl, Fin.init_snoc, Fin.take_eq_self]
  simp only [ht, rewardSum_etcTwoRounds, pullCount_etcTwoRounds, Nat.cast_one, div_one]
  refine getD_argmax_finRange_eq_of _ 1 (fun a ↦ ?_) (fun a ha ↦ ?_)
  · fin_cases a <;> norm_num
  · fin_cases a
    · norm_num at ha
    · decide

/-- The history of three rounds `(1, 2), (2, 2), (0, 1)` with three arms, the exploration rounds
of `etc 1`: the arms `1` and `2` tie for the largest mean `2`. -/
noncomputable def etcTieRounds : History 3 3 := ![(1, 2), (2, 2), (0, 1)]

theorem pullCount_etcTieRounds (i : Fin 3) : pullCount i etcTieRounds = 1 := by
  rw [pullCount_eq_sum, Fin.sum_univ_three]
  fin_cases i <;> simp [etcTieRounds]

theorem rewardSum_etcTieRounds (i : Fin 3) : rewardSum i etcTieRounds = if i = 0 then 1 else 2 := by
  fin_cases i <;> simp [rewardSum, Fin.sum_univ_three, etcTieRounds]

/-- After it, explore-then-commit with `m = 1` plays arm `1`, the least of the two arms with the
largest mean. -/
theorem etcArm_etcTieRounds : etcArm 1 etcTieRounds = 1 := by
  rw [etcArm_of_le 1 etcTieRounds (by norm_num)]
  change ((List.finRange 3).argmax fun i ↦ rewardSum i (Fin.take 3 le_rfl etcTieRounds) /
    pullCount i (Fin.take 3 le_rfl etcTieRounds)).getD 0 = 1
  simp only [Fin.take_eq_self, rewardSum_etcTieRounds, pullCount_etcTieRounds, Nat.cast_one,
    div_one]
  refine getD_argmax_finRange_eq_of _ 1 (fun a ↦ ?_) (fun a ha ↦ ?_)
  · fin_cases a <;> norm_num
  · fin_cases a
    · norm_num at ha
    · decide
    · decide

/-- So the kernel of `etc 1` after this history is the point mass at arm `1`. -/
example : (etc (k := 3) 1).kernel 3 etcTieRounds = Measure.dirac 1 := by
  rw [etc_kernel, Kernel.deterministic_apply, etcArm_etcTieRounds]

end Commitment

/-! ## Runs on reward stacks -/

section Stacks

/-- The stacks on which arm `1` always pays `1` and arm `0` pays `0`. -/
noncomputable def onePays : ℕ → Fin 2 → ℝ := fun _ j ↦ if j = 1 then 1 else 0

theorem argmax_onePays :
    ((List.finRange 2).argmax fun j ↦ empMean (fun s ↦ onePays s j) 1).getD 0 = 1 := by
  refine getD_argmax_finRange_eq_of _ 1 (fun a ↦ ?_) (fun a ha ↦ ?_)
  · fin_cases a <;> simp [empMean, onePays]
  · fin_cases a
    · norm_num [empMean, onePays] at ha
    · decide

/-- With `m = 1`, the first round explores arm `1` and the second arm `0`. -/
example (n : ℕ) (hn : n < 2) :
    etcArm 1 (detRun (fun _ h ↦ etcArm 1 h) onePays n) = Fin.ofNat 2 (n + 1) :=
  etcArm_of_lt 1 _ (by omega)

/-- Every later round plays arm `1`, the arm with the larger mean. -/
example (t : ℕ) (ht : 2 ≤ t) : etcArm 1 (detRun (fun _ h ↦ etcArm 1 h) onePays t) = 1 := by
  rw [etcArm_detRun_of_mul_le 1 onePays (show 1 * 2 ≤ t by omega), argmax_onePays]

/-- In `n ≥ 2` rounds, arm `0` is played once. -/
example (n : ℕ) (hn : 2 ≤ n) : pullCount 0 (detRun (fun _ h ↦ etcArm 1 h) onePays n) = 1 := by
  rw [pullCount_detRun_etcArm 1 onePays 0 (show 1 * 2 ≤ n by omega), argmax_onePays]
  simp

/-- In `n ≥ 2` rounds, arm `1` is played `n - 1` times. -/
example (n : ℕ) (hn : 2 ≤ n) :
    pullCount 1 (detRun (fun _ h ↦ etcArm 1 h) onePays n) = n - 1 := by
  rw [pullCount_detRun_etcArm 1 onePays 1 (show 1 * 2 ≤ n by omega), argmax_onePays]
  split_ifs with h
  · omega
  · exact absurd rfl h

/-- The pull-count bound with `i = 0` and `a = 1`: the mean of arm `1` is larger, so arm `0` is
played at most once, at every horizon. -/
example (n : ℕ) : pullCount 0 (detRun (fun _ h ↦ etcArm 1 h) onePays n) ≤ 1 := by
  have h := pullCount_detRun_etcArm_le 1 onePays n 0 1
  have hlt : ¬ empMean (fun s ↦ onePays s 1) 1 ≤ empMean (fun s ↦ onePays s 0) 1 := by
    simp [empMean, onePays]
  simpa [hlt] using h

/-- In fewer than `m k` rounds, every arm is played at most `m` times. -/
example (x : ℕ → Fin 3 → ℝ) (i : Fin 3) :
    pullCount i (detRun (fun _ h ↦ etcArm 2 h) x 5) ≤ 2 :=
  pullCount_detRun_etcArm_le_of_le 2 x i (by norm_num)

/-- With `m = 2`, the first three rounds of the run on `onePays` play the arms `1, 0, 1`: arm `1`
twice. -/
example : pullCount 1 (detRun (fun _ h ↦ etcArm 2 h) onePays 3) = 2 := by
  rw [pullCount_detRun_etcArm_of_le 2 onePays 1 3 (by norm_num), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]
  decide

/-- The stacks on which every entry of arm `j` of three arms is `j`. -/
noncomputable def etcArmIndex : ℕ → Fin 3 → ℝ := fun _ j ↦ j

/-- With `m = 2`, the first five rounds of the run on `etcArmIndex` play arm `1` at most twice. -/
example : pullCount 1 (detRun (fun _ h ↦ etcArm 2 h) etcArmIndex 5) ≤ 2 :=
  pullCount_detRun_etcArm_le_of_le 2 etcArmIndex 1 (by norm_num)

/-- The bound is attained: those five rounds play the arms `1, 2, 0, 1, 2`. -/
example : pullCount 1 (detRun (fun _ h ↦ etcArm 2 h) etcArmIndex 5) = 2 := by
  rw [pullCount_detRun_etcArm_of_le 2 etcArmIndex 1 5 (by norm_num), Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero]
  decide

/-- The stacks of two arms whose first entries are `1` for arm `0` and `0` for arm `1`, and whose
later entries are `0` for arm `0` and `5` for arm `1`. -/
noncomputable def etcFirstEntries : ℕ → Fin 2 → ℝ :=
  fun s j ↦ if s = 0 then (if j = 0 then 1 else 0) else (if j = 1 then 5 else 0)

/-- With `m = 1`, the means of the first entries are `1` for arm `0` and `0` for arm `1`: arm `0`
is the least maximizer. -/
theorem argmax_etcFirstEntries :
    ((List.finRange 2).argmax fun j ↦ empMean (fun s ↦ etcFirstEntries s j) 1).getD 0 = 0 :=
  getD_argmax_finRange_eq_of _ 0 (fun a ↦ by fin_cases a <;> simp [empMean, etcFirstEntries])
    (fun a _ ↦ Fin.zero_le a)

/-- The first two rounds of the run with `m = 1` play each arm once. -/
example : pullCount 0 (detRun (fun _ h ↦ etcArm 1 h) etcFirstEntries (1 * 2)) = 1 :=
  pullCount_detRun_etcArm_mul 1 etcFirstEntries 0

/-- After them the run commits to arm `0`, although every later entry of arm `1` is `5`. -/
theorem etcArm_etcFirstEntries (t : ℕ) (ht : 2 ≤ t) :
    etcArm 1 (detRun (fun _ h ↦ etcArm 1 h) etcFirstEntries t) = 0 := by
  rw [etcArm_detRun_of_mul_le 1 etcFirstEntries (show 1 * 2 ≤ t by omega), argmax_etcFirstEntries]

/-- The committed arm `0` has the larger mean of first entries. -/
example : empMean (fun s ↦ etcFirstEntries s 1) 1 ≤ empMean (fun s ↦ etcFirstEntries s 0) 1 :=
  empMean_le_of_etcArm_detRun_eq (m := 1) (x := etcFirstEntries) (t := 2) (by norm_num)
    (etcArm_etcFirstEntries 2 le_rfl) 1

/-- In `10` rounds the run plays arm `0` `1 + (10 - 2) = 9` times. -/
example : pullCount 0 (detRun (fun _ h ↦ etcArm 1 h) etcFirstEntries 10) = 9 := by
  rw [pullCount_detRun_etcArm 1 etcFirstEntries 0 (by norm_num), argmax_etcFirstEntries]
  decide

/-- And arm `1` once. -/
example : pullCount 1 (detRun (fun _ h ↦ etcArm 1 h) etcFirstEntries 10) = 1 := by
  rw [pullCount_detRun_etcArm 1 etcFirstEntries 1 (by norm_num), argmax_etcFirstEntries]
  decide

/-- The pull-count bound with `i = 0` and `a = 1`, whose mean is at most that of arm `0`: at most
`1 + (10 - 2) = 9` plays of arm `0` in `10` rounds, attained above. -/
example : pullCount 0 (detRun (fun _ h ↦ etcArm 1 h) etcFirstEntries 10) ≤ 9 := by
  have h := pullCount_detRun_etcArm_le 1 etcFirstEntries 10 0 1
  have hle : empMean (fun s ↦ etcFirstEntries s 1) 1 ≤ empMean (fun s ↦ etcFirstEntries s 0) 1 := by
    simp [empMean, etcFirstEntries]
  simpa [hle] using h

/-- On constant stacks all the means tie: with `3` arms and `m = 2`, the run commits to arm `0`,
which it plays `2 + (10 - 6) = 6` times in `10` rounds, and each other arm twice. -/
example (c : ℝ) (i : Fin 3) :
    pullCount i (detRun (fun _ h ↦ etcArm 2 h) (fun _ _ ↦ c) 10) = if i = 0 then 6 else 2 := by
  have h0 : ((List.finRange 3).argmax fun _ : Fin 3 ↦ empMean (fun _ ↦ c) 2).getD 0 = 0 :=
    getD_argmax_finRange_eq_of _ 0 (fun _ ↦ le_rfl) (fun a _ ↦ Fin.zero_le a)
  rw [pullCount_detRun_etcArm 2 _ i (show 2 * 3 ≤ 10 by norm_num), h0]
  by_cases hi : i = 0
  · subst hi
    simp
  · simp [hi, Ne.symm hi]

/-- With `m = 0` no round explores, and the run plays arm `0` in every round. -/
example (x : ℕ → Fin 3 → ℝ) (n : ℕ) : pullCount 0 (detRun (fun _ h ↦ etcArm 0 h) x n) = n := by
  have h0 : ((List.finRange 3).argmax fun j : Fin 3 ↦ empMean (fun s ↦ x s j) 0).getD 0 = 0 :=
    getD_argmax_finRange_eq_of _ 0 (fun _ ↦ by simp [empMean]) (fun a _ ↦ Fin.zero_le a)
  rw [pullCount_detRun_etcArm 0 x 0 (show 0 * 3 ≤ n by simp), h0]
  simp

end Stacks

/-! ## The policy -/

section Policy

variable {k : ℕ} [NeZero k] (ν : StochasticBandit k) (m : ℕ)

/-- The reward-stack law of `etc m` is the image of the law of the stacks under the run of
`etcArm m`. -/
example (n : ℕ) : rewardStackLaw ν (etc m) n =
    (Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law).map
      fun x ↦ (x, detRun (fun _ h ↦ etcArm m h) x n) :=
  rewardStackLaw_eq_map_detRun ν (etc m) (fun t ↦ measurable_etcArm m t) (fun _ ↦ rfl) n

/-- Under the canonical law of `etc m`, on any bandit, the expected pull count of every arm over
the first `m k` rounds is `m`. -/
example (i : Fin k) : ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν (etc m) (m * k) = m := by
  rw [integral_canonicalLaw_eq_integral_detRun ν (etc m) (fun t ↦ measurable_etcArm m t)
    (fun _ ↦ rfl) (m * k) (g := fun h ↦ (pullCount i h : ℝ))
    ((measurable_of_countable Nat.cast).comp (measurable_pullCount i))]
  simp [pullCount_detRun_etcArm_mul]

end Policy

end CSLibExtTest.MachineLearning.ETC
