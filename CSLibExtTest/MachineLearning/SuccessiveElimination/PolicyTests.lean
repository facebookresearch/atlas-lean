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

* The schedule of explicit sets of two arms, both arms in phases `0` and `1` and arm `1` alone
  from phase `2` on: its positions and arms in the first rounds.
* Two arms with constant reward stacks `x10`, every entry `1` for arm `0` and `0` for arm `1`,
  so that the means of the stacks are `1` and `0`:
  * radius `1/4`: the run plays arm `0`, then arm `1`, and its history of two rounds is the
    explicit history `h10`; after it the run has stopped, has drawn two samples, plays arm `0`,
    and each arm has been played once; measurable events and functions of the history evaluated
    at `h10` and at the history of the first round; the kernels of the policy at these histories;
  * radius `1/2`: a gap equal to twice the radius discards arm `1`;
  * radius `1`: both arms stay in play in every phase, the run alternates between them, never
    stops, and after four rounds each arm has been played twice with reward sums `2` and `0`.
-/

namespace CSLibExtTest.MachineLearning.SuccessiveElimination

open MeasureTheory ProbabilityTheory Finset
open Cslib.MachineLearning Cslib.MachineLearning.Bandit Cslib.MachineLearning.SuccessiveElimination

/-! ## The schedule of explicit sets -/

/-- Both arms of two in phases `0` and `1`, arm `1` alone from phase `2` on. -/
def A3 : ℕ → Finset (Fin 2) := fun s ↦ if s < 2 then univ else {1}

/-- The positions of rounds `0` to `6`: two rounds in each of phases `0` and `1`, then phase `2`
for ever. -/
example : (List.range 7).map (schedulePos A3) =
    [(0, 0), (0, 1), (1, 0), (1, 1), (2, 0), (2, 0), (2, 0)] := by
  decide

/-- Round `2` plays arm `0`, the first arm of phase `1`, and round `6` plays arm `1`, the arm
left in phase `2`. -/
example : scheduleArm A3 2 = 0 ∧ scheduleArm A3 6 = 1 := by
  have h2 : schedulePos A3 2 = (1, 0) := by decide
  have h6 : schedulePos A3 6 = (2, 0) := by decide
  rw [scheduleArm, scheduleArm, h2, h6]
  change (univ : Finset (Fin 2)).sort.getD 0 0 = 0 ∧ ({1} : Finset (Fin 2)).sort.getD 0 0 = 1
  rw [Fin.sort_univ, sort_singleton]
  decide

/-! ## Constant reward stacks -/

/-- Constant stacks: every entry of arm `0` is `1`, every entry of arm `1` is `0`. -/
noncomputable def x10 : ℕ → Fin 2 → ℝ := fun _ i ↦ if i = 0 then 1 else 0

/-- The means of the stacks `x10`. -/
local notation "Q10" => fun s i ↦ UCB.empMean (fun m ↦ x10 m i) s

/-- The constant radius `1/4`. -/
local notation "R4" => fun _ : ℕ ↦ (1 : ℝ) / 4

/-- The constant radius `1`. -/
local notation "R1" => fun _ : ℕ ↦ (1 : ℝ)

theorem empMean_x10 (s : ℕ) (hs : 1 ≤ s) (i : Fin 2) :
    UCB.empMean (fun m ↦ x10 m i) s = if i = 0 then 1 else 0 := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hs)
  by_cases hi : i = 0 <;> simp [UCB.empMean, x10, hi, hs']

theorem samplesThrough_zero' {k : ℕ} (q : ℕ → Fin k → ℝ) (r : ℕ → ℝ) :
    samplesThrough q r 0 = 0 := by
  simp [samplesThrough]

theorem one_lt_card_active_x10_zero (r : ℕ → ℝ) : ∀ u < 1, 1 < (active Q10 r u).card := by
  intro u hu
  obtain rfl : u = 0 := by omega
  simp

/-- The first phase draws two samples, whatever the radii. -/
theorem samplesThrough_x10_one (r : ℕ → ℝ) : samplesThrough Q10 r 1 = 2 := by
  rw [samplesThrough_succ, samplesThrough_zero']
  simp

/-! ### Radius `1/4` -/

/-- With radius `1/4`, the gap `1 ≥ 2 · (1/4)` leaves arm `0` alone after the first phase. -/
theorem active_x10_quarter : active Q10 R4 1 = {0} := by
  ext i
  fin_cases i <;> norm_num [active_succ, empMean_x10, Fin.forall_fin_two]

/-- The first two rounds play arm `0`, then arm `1` (`seArm_seRun_phase`, phase `0`). -/
theorem seArm_x10_quarter :
    seArm R4 (seRun R4 x10 0) = 0 ∧ seArm R4 (seRun R4 x10 1) = 1 := by
  have hs : ∀ u < 0, 1 < (active Q10 R4 u).card := fun u hu ↦ absurd hu (Nat.not_lt_zero u)
  have hc := one_lt_card_active_x10_zero R4 0 Nat.zero_lt_one
  have h0 := seArm_seRun_phase R4 x10 hs hc (j := 0) (by simp)
  have h1 := seArm_seRun_phase R4 x10 hs hc (j := 1) (by simp)
  rw [samplesThrough_zero', add_zero, active_zero, Fin.sort_univ] at h0
  rw [samplesThrough_zero', zero_add, active_zero, Fin.sort_univ] at h1
  rw [h0, h1]
  decide

/-- The history of one round that plays arm `0` with reward `1`. -/
noncomputable def h1r : History 2 1 := Fin.snoc (default : History 2 0) ((0 : Fin 2), (1 : ℝ))

/-- The history of two rounds that play arm `0` with reward `1`, then arm `1` with reward `0`. -/
noncomputable def h10 : History 2 2 := Fin.snoc h1r ((1 : Fin 2), (0 : ℝ))

theorem seRun_x10_one : seRun R4 x10 1 = h1r := by
  change Fin.snoc (seRun R4 x10 0) (seArm R4 (seRun R4 x10 0),
    x10 (pullCount (seArm R4 (seRun R4 x10 0)) (seRun R4 x10 0)) (seArm R4 (seRun R4 x10 0))) =
      h1r
  rw [seArm_x10_quarter.1, show x10 (pullCount 0 (seRun R4 x10 0)) 0 = 1 by simp [x10],
    show seRun R4 x10 0 = default from funext fun a ↦ a.elim0]
  rfl

/-- On the stacks `x10` with radius `1/4`, the history of the first two rounds is `h10`. -/
theorem seRun_x10_two : seRun R4 x10 2 = h10 := by
  change Fin.snoc (seRun R4 x10 1) (seArm R4 (seRun R4 x10 1),
    x10 (pullCount (seArm R4 (seRun R4 x10 1)) (seRun R4 x10 1)) (seArm R4 (seRun R4 x10 1))) =
      h10
  rw [seArm_x10_quarter.2, seRun_x10_one]
  simp [h10, x10]

/-- The phase of the round after `h1r` is phase `0`, and after `h10` it is phase `1`
(`sePhase`). -/
example : sePhase R4 h1r = 0 ∧ sePhase R4 h10 = 1 := by
  decide

/-- `isStopped_seRun` at phase `1`, after `n = 3` rounds: the run has stopped, has drawn the two
samples of phase `0`, and plays arm `0`. -/
example : IsStopped R4 (seRun R4 x10 3) ∧ seSamples R4 (seRun R4 x10 3) = 2 ∧
    seArm R4 (seRun R4 x10 3) = 0 := by
  have h := isStopped_seRun R4 x10 (c := 1) (n := 3)
    (by rw [active_x10_quarter]; simp) (by rw [samplesThrough_x10_one]; norm_num)
  rw [samplesThrough_x10_one] at h
  exact ⟨h.1, h.2.1, h.2.2 0 (by rw [active_x10_quarter]; simp)⟩

/-- `isStopped_seRun` at the explicit history `h10`: successive elimination has stopped after it,
has drawn two samples, and chooses arm `0`. -/
theorem stop_h10 : IsStopped R4 h10 ∧ seSamples R4 h10 = 2 ∧ seArm R4 h10 = 0 := by
  have h := isStopped_seRun R4 x10 (c := 1) (n := 2)
    (by rw [active_x10_quarter]; simp) (samplesThrough_x10_one _).le
  rw [samplesThrough_x10_one, seRun_x10_two] at h
  exact ⟨h.1, h.2.1, h.2.2 0 (by rw [active_x10_quarter]; simp)⟩

/-- `isStopped_seRun_iff`: after one round the run has not stopped, and after two it has. -/
example : ¬ IsStopped R4 (seRun R4 x10 1) ∧ IsStopped R4 (seRun R4 x10 2) := by
  refine ⟨?_, (isStopped_seRun_iff R4 x10 2).2
    ⟨1, by rw [active_x10_quarter]; simp, (samplesThrough_x10_one _).le⟩⟩
  rw [isStopped_seRun_iff]
  rintro ⟨c, hc, hn⟩
  rcases Nat.eq_zero_or_pos c with rfl | hpos
  · simp at hc
  · have := (monotone_nat_of_le_succ (f := samplesThrough Q10 R4)
      fun T => by rw [samplesThrough_succ]; omega) (Nat.one_le_iff_ne_zero.2 hpos.ne')
    rw [samplesThrough_x10_one] at this
    omega

/-- `pullCount_seRun_samplesThrough` at the start of phase `1`, round `2`: arm `1` has been
played once. -/
example : pullCount 1 (seRun R4 x10 2) = 1 := by
  have h := pullCount_seRun_samplesThrough R4 x10 (one_lt_card_active_x10_zero _) 1
  rw [samplesThrough_x10_one] at h
  rw [h]
  refine le_antisymm ?_ (card_pos.2 ⟨0, ?_⟩)
  · exact (card_le_card (filter_subset _ _)).trans_eq (card_range 1)
  · simp

/-- `pullCount_seRun_samplesThrough_of_card_le_one` at phase `3`, after the stop: the samples
drawn are those of phase `0`, and arm `1` has been played once in them. -/
example : pullCount 1 (seRun R4 x10 2) = 1 := by
  have h1 : (active Q10 R4 1).card ≤ 1 := by rw [active_x10_quarter]; simp
  have hc : (active Q10 R4 3).card ≤ 1 :=
    (card_le_card (active_antitone (by norm_num : 1 ≤ 3))).trans h1
  have h := pullCount_seRun_samplesThrough_of_card_le_one R4 x10 hc 1
  rw [samplesThrough_eq_of_card_le_one h1 (by norm_num : 1 ≤ 3), samplesThrough_x10_one] at h
  rw [h]
  have he : ((range 3).filter fun t => 1 < #(active Q10 R4 t) ∧ 1 ∈ active Q10 R4 t) = {0} := by
    ext t
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    · have hcard : (active Q10 R4 t).card ≤ 1 :=
        (card_le_card (active_antitone (Nat.one_le_iff_ne_zero.2 ht))).trans h1
      simp only [mem_filter, mem_range, mem_singleton, not_lt_of_ge hcard, false_and, and_false, ht]
  simp only [armSamplesThrough, he, card_singleton]

/-- Measurability (`measurable_seArm`) of the event that the arm chosen after two rounds is arm
`0`, which holds at `h10`; and of the event that the arm chosen after one round is arm `0`, which
fails at `h1r`. -/
example : MeasurableSet {h : History 2 2 | seArm R4 h = 0} ∧ h10 ∈ {h | seArm R4 h = 0} ∧
    MeasurableSet {h : History 2 1 | seArm R4 h = 0} ∧ h1r ∉ {h | seArm R4 h = 0} := by
  refine ⟨measurable_seArm R4 2 (measurableSet_singleton 0), stop_h10.2.2,
    measurable_seArm R4 1 (measurableSet_singleton 0), ?_⟩
  rw [Set.mem_ofPred_eq, ← seRun_x10_one, seArm_x10_quarter.2]
  decide

/-- Measurability (`measurableSet_isStopped`) of the stop after two rounds, which holds at `h10`,
and after one round, which fails at `h1r`. -/
example : MeasurableSet {h : History 2 2 | IsStopped R4 h} ∧ h10 ∈ {h | IsStopped R4 h} ∧
    MeasurableSet {h : History 2 1 | IsStopped R4 h} ∧ h1r ∉ {h | IsStopped R4 h} := by
  refine ⟨measurableSet_isStopped R4 2, stop_h10.1, measurableSet_isStopped R4 1, ?_⟩
  rw [Set.mem_ofPred_eq, ← seRun_x10_one, isStopped_seRun_iff]
  rintro ⟨c, hc, hn⟩
  rcases Nat.eq_zero_or_pos c with rfl | hpos
  · simp at hc
  · have := (monotone_nat_of_le_succ (f := samplesThrough Q10 R4)
      fun T => by rw [samplesThrough_succ]; omega) (Nat.one_le_iff_ne_zero.2 hpos.ne')
    rw [samplesThrough_x10_one] at this
    omega

/-- Measurability (`measurable_seSamples`) of the event that two samples were drawn before the
phase of round `3`, which holds at `h10`. -/
example : MeasurableSet {h : History 2 2 | seSamples R4 h = 2} ∧ h10 ∈ {h | seSamples R4 h = 2} :=
  ⟨measurable_seSamples R4 2 (measurableSet_singleton 2), stop_h10.2.1⟩

/-- `sePolicy_kernel`: after `h10` the policy puts mass `1` on arm `0`, and after `h1r` the
mass of arm `1` is `1`. -/
example : (sePolicy R4).kernel 2 h10 = Measure.dirac 0 ∧ (sePolicy R4).kernel 1 h1r {1} = 1 := by
  refine ⟨by rw [sePolicy_kernel, Kernel.deterministic_apply, stop_h10.2.2], ?_⟩
  rw [sePolicy_kernel, Kernel.deterministic_apply, ← seRun_x10_one, seArm_x10_quarter.2]
  exact Measure.dirac_apply_of_mem (Set.mem_singleton 1)

/-! ### Radius `1/2` -/

/-- A gap equal to the threshold discards (`isStopped_seRun`): with radius `1/2`, the gap
`1 = 2 · (1/2)` leaves arm `0` alone, and the run plays it in round `5`. -/
example : seArm (fun _ ↦ 1 / 2) (seRun (fun _ ↦ 1 / 2) x10 4) = 0 := by
  have h1 : active Q10 (fun _ ↦ (1 : ℝ) / 2) 1 = {0} := by
    ext i
    fin_cases i <;> norm_num [active_succ, empMean_x10, Fin.forall_fin_two]
  exact (isStopped_seRun (fun _ ↦ 1 / 2) x10 (c := 1) (n := 4) (by rw [h1]; simp)
    (by rw [samplesThrough_x10_one]; norm_num)).2.2 0 (by rw [h1]; simp)

/-! ### Radius `1` -/

/-- With radius `1`, the gap `1 < 2 · 1` keeps both arms in play in every phase. -/
theorem active_x10_one_apply : ∀ s, active Q10 R1 s = univ
  | 0 => rfl
  | s + 1 => by
    rw [active_succ, active_x10_one_apply s]
    ext i
    fin_cases i <;> norm_num [empMean_x10 (s + 1) (by omega), Fin.forall_fin_two]

theorem active_x10_one : active Q10 R1 = fun _ ↦ univ := funext active_x10_one_apply

theorem samplesThrough_x10_one_two : samplesThrough Q10 R1 2 = 4 := by
  rw [samplesThrough_succ (T := 1), samplesThrough_x10_one, active_x10_one]
  simp

/-- `seArm_seRun`: the run alternates between the arms; round `6` is the second round of phase
`2` and plays arm `1`. -/
example : seArm R1 (seRun R1 x10 5) = 1 := by
  have hp : schedulePos (fun _ : ℕ ↦ (univ : Finset (Fin 2))) 5 = (2, 1) := by decide
  rw [seArm_seRun, active_x10_one, scheduleArm, hp, Fin.sort_univ]
  decide

/-- `seArm_seRun_phase` in phase `1`: round `4`, after the two samples of phase `0` and one of
phase `1`, plays arm `1`. -/
example : seArm R1 (seRun R1 x10 3) = 1 := by
  have h := seArm_seRun_phase R1 x10 (s := 1) (j := 1)
    (fun u _ ↦ by rw [active_x10_one]; simp) (by rw [active_x10_one]; simp)
    (by rw [active_x10_one]; simp)
  rw [samplesThrough_x10_one, active_x10_one, Fin.sort_univ] at h
  exact h.trans (by decide)

/-- `isStopped_seRun_iff`: with radius `1` the run never stops, for instance after six rounds. -/
example : ¬ IsStopped R1 (seRun R1 x10 6) := by
  rw [isStopped_seRun_iff]
  rintro ⟨c, hc, -⟩
  rw [active_x10_one] at hc
  simp at hc

/-- `pullCount_seRun_samplesThrough` at the start of phase `2`, round `4`: each arm has been
played in both earlier phases. -/
example : pullCount 1 (seRun R1 x10 4) = 2 := by
  have h := pullCount_seRun_samplesThrough R1 x10 (s := 2)
    (fun u _ ↦ by rw [active_x10_one]; simp) 1
  rw [samplesThrough_x10_one_two] at h
  rw [h]
  simp [armSamplesThrough, active_x10_one_apply]

/-- `pullCount_rewardSum_seRun_samplesThrough` at the start of phase `2`, round `4`: arm `0` has
been played twice with reward sum `2`, and arm `1` twice with reward sum `0`. -/
example : pullCount 0 (seRun R1 x10 4) = 2 ∧ UCB.rewardSum 0 (seRun R1 x10 4) = 2 ∧
    pullCount 1 (seRun R1 x10 4) = 2 ∧ UCB.rewardSum 1 (seRun R1 x10 4) = 0 := by
  have h0 := pullCount_rewardSum_seRun_samplesThrough R1 x10 (s := 2) (i := 0)
    (fun u _ ↦ by rw [active_x10_one]; simp) (fun u _ ↦ by rw [active_x10_one]; simp)
  have h1 := pullCount_rewardSum_seRun_samplesThrough R1 x10 (s := 2) (i := 1)
    (fun u _ ↦ by rw [active_x10_one]; simp) (fun u _ ↦ by rw [active_x10_one]; simp)
  rw [samplesThrough_x10_one_two] at h0 h1
  refine ⟨h0.1, h0.2.trans ?_, h1.1, h1.2.trans ?_⟩ <;>
    norm_num [x10, sum_range_succ]

end CSLibExtTest.MachineLearning.SuccessiveElimination
