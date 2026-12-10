/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.SuccessiveElimination.Policy

/-!
# Successive elimination policy tests

* The schedule of three arms that all stay in play plays them in increasing order, phase after
  phase.
* The rewards read off a history and their means.
* The run on reward stacks for two arms with constant rewards `1` and `0`: with radius `1/4` it
  plays arm `0`, then arm `1`, has then stopped after two samples, and replays arm `0`; at the
  start of the second phase each arm has been played once. A gap equal to twice the radius
  (radius `1/2`) discards too, and a smaller gap (radius `1`) keeps both arms in play.
* The kernels of the policy are point masses, and expectations under the canonical law are
  expectations on the run on reward stacks.
-/

namespace CSLibExtTest.MachineLearning.SuccessiveElimination

open MeasureTheory ProbabilityTheory Finset
open Cslib.MachineLearning Cslib.MachineLearning.Bandit Cslib.MachineLearning.SuccessiveElimination

/-! ## The schedule -/

/-- With three arms always in play, round `3 s + j`, `j < 3`, plays arm `j`. -/
example (s : ℕ) (j : Fin 3) :
    scheduleArm (fun _ ↦ (univ : Finset (Fin 3))) (3 * s + j) = j := by
  have h := schedulePos_phase (fun _ ↦ (univ : Finset (Fin 3))) (s := s) (fun _ _ ↦ by simp)
    (by simp) (j := j) (by simp)
  simp only [sum_const, card_range, card_univ, Fintype.card_fin, smul_eq_mul] at h
  rw [scheduleArm, mul_comm, h, Fin.sort_univ]
  fin_cases j <;> rfl

/-- With three arms always in play, phase `s` starts at round `3 s`. -/
example (s : ℕ) : schedulePos (fun _ ↦ (univ : Finset (Fin 3))) (3 * s) = (s, 0) := by
  have h := schedulePos_start (fun _ ↦ (univ : Finset (Fin 3)))
    (s := s) fun _ _ ↦ by simp
  simpa [mul_comm] using h

/-! ## Rewards read off a history -/

/-- The history of two rounds that play arm `0` with rewards `5` and `7`. -/
noncomputable def h57 : History 2 2 :=
  Fin.snoc (Fin.snoc (default : History 2 0) ((0 : Fin 2), (5 : ℝ))) ((0 : Fin 2), (7 : ℝ))

/-- Its rewards of arm `0` are `5` and `7`, and arm `1` has none. -/
theorem nthReward_h57 : nthReward 0 h57 0 = 5 ∧ nthReward 0 h57 1 = 7 ∧ nthReward 1 h57 0 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [h57, nthReward_snoc, pullCount_snoc]
    simp [nthReward, pullCount]

/-- The mean of its two rewards of arm `0` is `6`. -/
example : histMean h57 2 0 = 6 := by
  rw [histMean, UCB.empMean, sum_range_succ, sum_range_one, nthReward_h57.1, nthReward_h57.2.1]
  norm_num

/-! ## The run on reward stacks -/

/-- Constant stacks: every entry of arm `0` is `1`, every entry of arm `1` is `0`. -/
noncomputable def x10 : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else 0

theorem empMean_x10 (s : ℕ) (hs : 1 ≤ s) (i : Fin 2) :
    UCB.empMean (fun m ↦ x10 m i) s = if i = 0 then 1 else 0 := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hs)
  by_cases hi : i = 0 <;> simp [UCB.empMean, x10, hi, hs']

/-- On these stacks, with radius `1/4`, the arms in play are both arms, then arm `0` alone. -/
theorem active_x10_one :
    active (fun s i ↦ UCB.empMean (fun m ↦ x10 m i) s) (fun _ ↦ 1 / 4) 1 = {0} := by
  ext i
  fin_cases i <;> norm_num [active_succ, empMean_x10, Fin.forall_fin_two]

/-- In the first phase both arms are in play. -/
theorem one_lt_card_active_x10_zero (r : ℕ → ℝ) : ∀ u < 1, 1 < (active
    (fun s i ↦ UCB.empMean (fun m ↦ x10 m i) s) r u).card := by
  intro u hu
  obtain rfl : u = 0 := by omega
  simp

/-- The first phase draws two samples. -/
theorem samplesThrough_x10_one (r : ℕ → ℝ) :
    samplesThrough (fun s i ↦ UCB.empMean (fun m ↦ x10 m i) s) r 1 = 2 := by
  rw [samplesThrough_eq_sum_card (one_lt_card_active_x10_zero r), sum_range_one, active_zero,
    card_univ, Fintype.card_fin]

/-- The first two rounds play arm `0`, then arm `1`. -/
example : seArm (fun _ ↦ 1 / 4) (seRun (fun _ ↦ 1 / 4) x10 0) = 0 ∧
    seArm (fun _ ↦ 1 / 4) (seRun (fun _ ↦ 1 / 4) x10 1) = 1 := by
  have hs : ∀ u < 0, 1 < (active (fun s i ↦ UCB.empMean (fun m ↦ x10 m i) s)
      (fun _ ↦ (1 : ℝ) / 4) u).card := fun u hu ↦ absurd hu (Nat.not_lt_zero u)
  have hc := one_lt_card_active_x10_zero (fun _ ↦ (1 : ℝ) / 4) 0 Nat.zero_lt_one
  have h0 := seArm_seRun_phase (fun _ ↦ 1 / 4) x10 hs hc (j := 0) (by simp)
  have h1 := seArm_seRun_phase (fun _ ↦ 1 / 4) x10 hs hc (j := 1) (by simp)
  rw [samplesThrough_eq_sum_card hs, active_zero, Fin.sort_univ] at h0 h1
  simp only [range_zero, sum_empty] at h0 h1
  rw [h0, h1]
  decide

/-- From round `2` on, the run has stopped after two samples and plays arm `0`, the only arm
left. -/
example (n : ℕ) (hn : 2 ≤ n) : seStopped (fun _ ↦ 1 / 4) (seRun (fun _ ↦ 1 / 4) x10 n) ∧
    seSamples (fun _ ↦ 1 / 4) (seRun (fun _ ↦ 1 / 4) x10 n) = 2 ∧
    seArm (fun _ ↦ 1 / 4) (seRun (fun _ ↦ 1 / 4) x10 n) = 0 := by
  have h := seStopped_seRun (fun _ ↦ 1 / 4) x10 (c := 1) (n := n)
    (by rw [active_x10_one]; simp) (by rw [samplesThrough_x10_one]; exact hn)
  rw [samplesThrough_x10_one] at h
  exact ⟨h.1, h.2.1, h.2.2 0 (by rw [active_x10_one]; simp)⟩

/-- After one round the run has not stopped. -/
example : ¬ seStopped (fun _ ↦ 1 / 4) (seRun (fun _ ↦ 1 / 4) x10 1) := by
  rw [seStopped_seRun_iff]
  rintro ⟨c, hc, hn⟩
  rcases Nat.eq_zero_or_pos c with rfl | hpos
  · simp at hc
  · have := samplesThrough_mono (q := fun s i ↦ UCB.empMean (fun m ↦ x10 m i) s)
      (r := fun _ ↦ (1 : ℝ) / 4) (Nat.one_le_iff_ne_zero.2 hpos.ne')
    rw [samplesThrough_x10_one] at this
    omega

/-- A gap equal to the threshold discards: with radius `1/2`, the gap `1 = 2 · (1/2)` leaves arm
`0` alone, and the run plays it from round `2` on. -/
example (n : ℕ) (hn : 2 ≤ n) : seArm (fun _ ↦ 1 / 2) (seRun (fun _ ↦ 1 / 2) x10 n) = 0 := by
  have h1 : active (fun s i ↦ UCB.empMean (fun m ↦ x10 m i) s) (fun _ ↦ (1 : ℝ) / 2) 1 = {0} := by
    ext i
    fin_cases i <;> norm_num [active_succ, empMean_x10, Fin.forall_fin_two]
  exact (seStopped_seRun (fun _ ↦ 1 / 2) x10 (c := 1) (n := n) (by rw [h1]; simp)
    (by rw [samplesThrough_x10_one]; exact hn)).2.2 0 (by rw [h1]; simp)

/-- With radius `1`, the gap `1 < 2 · 1` keeps both arms, and round `2` starts the second phase
with arm `0`. -/
example : seArm (fun _ ↦ 1) (seRun (fun _ ↦ 1) x10 2) = 0 := by
  have h1 : active (fun s i ↦ UCB.empMean (fun m ↦ x10 m i) s) (fun _ ↦ (1 : ℝ)) 1 = univ := by
    ext i
    fin_cases i <;> norm_num [active_succ, empMean_x10, Fin.forall_fin_two]
  have hs : ∀ u < 1, 1 < (active (fun s i ↦ UCB.empMean (fun m ↦ x10 m i) s)
      (fun _ ↦ (1 : ℝ)) u).card := one_lt_card_active_x10_zero _
  have h := seArm_seRun_phase (fun _ ↦ 1) x10 hs (by rw [h1]; simp) (j := 0) (by rw [h1]; simp)
  rw [samplesThrough_x10_one, h1, Fin.sort_univ] at h
  rw [h]
  rfl

/-- At the start of the second phase, round `2`, each arm has been played once, and its rewards
sum to the first entry of its stack. -/
example (i : Fin 2) : pullCount i (seRun (fun _ ↦ 1 / 4) x10 2) = 1 ∧
    UCB.rewardSum i (seRun (fun _ ↦ 1 / 4) x10 2) = x10 0 i := by
  have h := pullCount_rewardSum_seRun_samplesThrough (fun _ ↦ 1 / 4) x10
    (one_lt_card_active_x10_zero _) (i := i) fun u hu ↦ by
      obtain rfl : u = 0 := by omega
      simp
  rw [samplesThrough_x10_one, sum_range_one] at h
  exact h

/-! ## The policy -/

/-- The kernel of the policy is the point mass at the arm chosen. -/
example {k : ℕ} [NeZero k] (r : ℕ → ℝ) (t : ℕ) (h : History k t) :
    (sePolicy r).kernel t h = Measure.dirac (seArm r h) := by
  rw [sePolicy_kernel, Kernel.deterministic_apply]

/-- Expectations under the canonical law are expectations on the run on reward stacks. -/
example {k : ℕ} [NeZero k] (ν : StochasticBandit k) (r : ℕ → ℝ) (n : ℕ) (i : Fin k) :
    ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν (sePolicy r) n =
      ∫ x, (pullCount i (seRun r x n) : ℝ) ∂Measure.infinitePi fun _ : ℕ ↦ Measure.pi ν.law :=
  integral_canonicalLaw_eq_integral_detRun ν (sePolicy r) (fun t ↦ measurable_seArm r t)
    (fun _ ↦ rfl) n ((measurable_of_countable Nat.cast).comp (measurable_pullCount i))

end CSLibExtTest.MachineLearning.SuccessiveElimination
