/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Defs.LinearOrder
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Preemptive single-machine scheduling and SRPT optimality

This file develops the discrete-time single-machine model `1 | pmtn, r_j | ∑ C_j`
and states the optimality of the shortest-remaining-processing-time (SRPT) rule.

## Sources

* Schrage, "A proof of the optimality of the shortest remaining processing time
  discipline", Operations Research 16(3):687-690, 1968.
* Stein-Mohan, IEOR 8100 lecture 8, Columbia, 2016.

## Model conventions

* Time is discrete: a schedule assigns every unit slot `t : Nat` to at most one
  job (`none` means the machine idles). Preemption and idling are allowed.
* Jobs form a finite linearly ordered type `J`; job data (release time and a
  strictly positive processing time) is given by `Job` pointwise on `J`.
* Service is counted on strict prefixes: `servedBefore sched j t` counts
  the slots `s < t` running `j`. With no earlier service (e.g. in a valid schedule), a job run
  on slots `[r, r + p)` with `r = (jobs j).release`, `p = (jobs j).processing`, has served count
  `p` at time `r + p`; unconditionally, the served count increases by `p` across the block.
* Completion is the least `t` attaining the processing requirement. A job that
  never completes defaults to `0` (see `completionTime`); `Completes` selects
  the jobs whose completion times are genuine rather than the default.
* Flow time is completion minus release with Nat subtraction, which is exact on
  completing valid schedules since release precedes completion there.
* Total flow: `∑ (C_j - r_j) = ∑ C_j - ∑ r_j` holds when every `r_j ≤ C_j`, in
  particular on valid schedules completing every job, so either objective
  yields the same optimal schedules there. With Nat subtraction it can fail
  otherwise (a job that never completes contributes `0 - r_j = 0`).

## Main results

* `srpt_optimal`: the SRPT schedule is valid, completes every job, and has
  least total flow time among all valid schedules completing every job. The
  proof shows SRPT completes at least as many jobs at each integer horizon,
  and summing the numbers still unfinished compares total completion times.
-/

@[expose] public section

universe u

namespace Cslib.Scheduling.SingleMachine.Preemptive

/-- A job: a release time and a strictly positive processing time, both in
discrete unit slots. Job data for a job type `J` is given pointwise as
`jobs : J → Job`, keeping field access direct for later computation. -/
structure Job where
  /-- Release time: the first slot at which the job may run. -/
  release : Nat
  /-- Processing time in unit slots; strictly positive by `pos`. -/
  processing : Nat
  /-- Processing times are strictly positive. -/
  pos : 0 < processing

/-- Number of slots `s < t` in which schedule `sched` runs job `j`.

Counts the slots of `Finset.range t` where `sched` outputs `some j`, so the
count depends only on the strict prefix of the schedule before `t`. With no earlier
service (e.g. in a valid schedule), taking `r = (jobs j).release` and
`p = (jobs j).processing`, a job `j` run on slots `[r, r + p)` has served count `p` at time
`r + p`; unconditionally, the served count increases by `p` across that block.
The count depends only on the schedule, not on the job data. -/
def servedBefore {J : Type u} [DecidableEq J]
    (sched : Nat → Option J) (j : J) (t : Nat) : Nat :=
  ((Finset.range t).filter (fun s => sched s = some j)).card

/-- A schedule is valid when every job it runs is already released.

`ValidSchedule jobs sched` holds when `sched t = some j` implies
`(jobs j).release ≤ t` for all slots `t` and jobs `j`. Idling (`none`) and
preemption (leaving a started job and resuming it later) are allowed. -/
def ValidSchedule {J : Type u} (jobs : J → Job) (sched : Nat → Option J) : Prop :=
  ∀ t j, sched t = some j → (jobs j).release ≤ t

/-- Completion time of job `j`: the least `t` with
`(jobs j).processing ≤ servedBefore sched j t`.

Defined noncomputably via `Nat.find` under a classical case split on whether
the job ever completes. Jobs that never complete default to `0`; see
`Completes` for the predicate selecting jobs that really finish. With no earlier
service (e.g. in a valid schedule), taking `r = (jobs j).release` and `p = (jobs j).processing`,
a job run on slots `[r, r + p)` completes at `r + p`, giving flow `p`. -/
noncomputable def completionTime {J : Type u} [DecidableEq J] (jobs : J → Job)
    (sched : Nat → Option J) (j : J) : Nat :=
  haveI := Classical.propDecidable
    (∃ t, (jobs j).processing ≤ servedBefore sched j t)
  if h : ∃ t, (jobs j).processing ≤ servedBefore sched j t then Nat.find h
  else 0

/-- `Completes jobs sched j` holds when job `j` receives its full processing:
some `t` has `(jobs j).processing ≤ servedBefore sched j t`.

This is the hypothesis selecting schedules whose `completionTime` values are
genuine (attaining the processing requirement) rather than the `0` default. -/
def Completes {J : Type u} [DecidableEq J] (jobs : J → Job)
    (sched : Nat → Option J) (j : J) : Prop :=
  ∃ t, (jobs j).processing ≤ servedBefore sched j t

/-- Remaining processing time of job `j` just before slot `t`: the processing
requirement minus the service received on slots `s < t`.

Nat subtraction truncates at zero, so over-served jobs report `0` remaining. -/
def remaining {J : Type u} [DecidableEq J] (jobs : J → Job)
    (sched : Nat → Option J) (j : J) (t : Nat) : Nat :=
  (jobs j).processing - servedBefore sched j t

/-- One-slot greedy choice for SRPT given the strict prefix before slot `t`.

Among the jobs released by `t` (`(jobs j).release ≤ t`) that are unfinished
(`0 < remaining jobs pref j t`, computed from the prefix `pref`), runs one
with least remaining processing time, breaking ties by least `j` in the linear
order. Returns `none` (idle) when no job is released and unfinished. Selection
minimizes the remaining time over the candidate image and then takes the least
job attaining that minimum. -/
def srptChoice {J : Type u} [Fintype J] [LinearOrder J] [DecidableEq J]
    (jobs : J → Job) (pref : Nat → Option J) (t : Nat) : Option J :=
  let cands := Finset.univ.filter
    (fun j => (jobs j).release ≤ t ∧ 0 < remaining jobs pref j t)
  if h : cands.Nonempty then
    let rems := cands.image (fun j => remaining jobs pref j t)
    let best := rems.min' (h.image (fun j => remaining jobs pref j t))
    let sub := cands.filter (fun j => remaining jobs pref j t = best)
    let hsub : sub.Nonempty := by
      have hmem : best ∈ rems := Finset.min'_mem _ _
      obtain ⟨j, hjc, hjr⟩ := Finset.mem_image.mp hmem
      exact ⟨j, Finset.mem_filter.mpr ⟨hjc, hjr⟩⟩
    some (sub.min' hsub)
  else none

/-- Prefix schedules for SRPT: `srptPrefix jobs t` agrees with the SRPT
schedule on all slots `s < t` and is idle (`none`) elsewhere.

`srptPrefix jobs 0` is everywhere idle; `srptPrefix jobs (t + 1)` extends the
`t`-prefix with the greedy `srptChoice` at slot `t`. Remaining times at slot
`t` are computed from the `t`-prefix, i.e. from service on slots `s < t`. -/
def srptPrefix {J : Type u} [Fintype J] [LinearOrder J] [DecidableEq J]
    (jobs : J → Job) : Nat → Nat → Option J
  | 0, _ => none
  | t + 1, s =>
      if s = t then srptChoice jobs (srptPrefix jobs t) t
      else srptPrefix jobs t s

/-- The shortest-remaining-processing-time (SRPT) schedule for `jobs`.

At each slot `t`, among the jobs released by `t` and unfinished before `t`,
runs one with least remaining processing time, breaking ties by least `j`;
idles when no job is released and unfinished. Defined slot by slot from the
prefixes in `srptPrefix`, so slot `t` runs `srptChoice` on the strict prefix
before `t`. It is a total function `Nat → Option J` defined for every slot, but it is a
specification rather than an efficient computation: evaluating a later slot recomputes
all earlier prefixes from scratch, so the cost grows faster than any polynomial in `t`. -/
def srptSchedule {J : Type u} [Fintype J] [LinearOrder J] [DecidableEq J]
    (jobs : J → Job) : Nat → Option J :=
  fun t => srptPrefix jobs (t + 1) t

/-- Total flow time of a schedule: the sum over all jobs of
`completionTime jobs sched j - (jobs j).release`.

Flow time is completion minus release (Nat subtraction). Total flow satisfies
`∑ (C_j - r_j) = ∑ C_j - ∑ r_j` when every `r_j ≤ C_j`, in particular on valid
schedules completing every job, so minimizing either is equivalent there. With
Nat subtraction it can fail otherwise (a job that never completes contributes
`0 - r_j = 0`). Noncomputable, inheriting the classical case split in
`completionTime`. -/
noncomputable def totalFlowTime {J : Type u} [Fintype J] [DecidableEq J]
    (jobs : J → Job) (sched : Nat → Option J) : Nat :=
  Finset.sum Finset.univ (fun j => completionTime jobs sched j - (jobs j).release)

private theorem srptChoice_valid {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) (pref : Nat → Option J) (t : Nat)
    (j : J) (h : srptChoice jobs pref t = some j) :
    (jobs j).release ≤ t := by
  simp only [srptChoice] at h
  split at h
  next heq =>
    cases h
    let cands := Finset.univ.filter
      (fun j => (jobs j).release ≤ t ∧ 0 < remaining jobs pref j t)
    let rems := cands.image (fun j => remaining jobs pref j t)
    let best := rems.min' (heq.image (fun j => remaining jobs pref j t))
    let sub := cands.filter (fun j => remaining jobs pref j t = best)
    have hsub : sub.Nonempty := by
      have hmem : best ∈ rems := Finset.min'_mem _ _
      obtain ⟨j, hjc, hjr⟩ := Finset.mem_image.mp hmem
      exact ⟨j, Finset.mem_filter.mpr ⟨hjc, hjr⟩⟩
    have hmin : sub.min' hsub ∈ sub := Finset.min'_mem _ _
    have hcand := (Finset.mem_filter.mp hmin).1
    have hrel := (Finset.mem_filter.mp hcand).2
    exact hrel.1
  next heq =>
    cases h

private theorem srpt_valid {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) :
    ValidSchedule jobs (srptSchedule jobs) := by
  intro t j h
  have heq : srptSchedule jobs t =
      srptChoice jobs (srptPrefix jobs t) t := by
    simp [srptSchedule, srptPrefix]
  rw [heq] at h
  exact srptChoice_valid jobs (srptPrefix jobs t) t j h

private theorem srpt_svc_prefix_agree {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job) (t : Nat) :
    ∀ s, s < t → srptPrefix jobs t s = srptSchedule jobs s := by
  induction t with
  | zero =>
      intro s h
      omega
  | succ t ih =>
      intro s h
      by_cases hs : s = t
      · subst hs
        simp [srptSchedule]
      · have hst : s < t := by omega
        have ihs := ih s hst
        have hpre : srptPrefix jobs (t + 1) s =
            srptPrefix jobs t s := by
          simp [srptPrefix, hs]
        rw [hpre]
        exact ihs

private theorem srpt_svc_served_prefix {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job) (j : J) (t : Nat) :
    servedBefore (srptPrefix jobs t) j t =
      servedBefore (srptSchedule jobs) j t := by
  simp only [servedBefore]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_range]
  by_cases hs : s < t
  · have hag := srpt_svc_prefix_agree jobs t s hs
    simp [hs, hag]
  · simp [hs]

private theorem srpt_svc_step_add {J : Type u} [DecidableEq J]
    (sched : Nat → Option J) (k : J) (T : Nat)
    (h : sched T = some k) :
    servedBefore sched k (T + 1) =
      servedBefore sched k T + 1 := by
  simp only [servedBefore, Finset.range_add_one, Finset.filter_insert]
  rw [ite_eq_left h]
  have hnot : T ∉ (Finset.range T).filter
      (fun s => sched s = some k) := by
    intro hmem
    simp only [Finset.mem_filter, Finset.mem_range] at hmem
    omega
  rw [Finset.card_insert_of_notMem hnot]

private theorem srpt_svc_step_eq {J : Type u} [DecidableEq J]
    (sched : Nat → Option J) (k : J) (T : Nat)
    (h : sched T ≠ some k) :
    servedBefore sched k (T + 1) =
      servedBefore sched k T := by
  simp only [servedBefore, Finset.range_add_one, Finset.filter_insert]
  rw [ite_eq_right h]

private theorem srpt_svc_choice_mem {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job)
    (pref : Nat → Option J) (t : Nat) (k : J)
    (h : srptChoice jobs pref t = some k) :
    (jobs k).release ≤ t ∧ 0 < remaining jobs pref k t := by
  simp only [srptChoice] at h
  split at h
  next heq =>
    cases h
    let cands := Finset.univ.filter
      (fun j => (jobs j).release ≤ t ∧ 0 < remaining jobs pref j t)
    let rems := cands.image (fun j => remaining jobs pref j t)
    let best := rems.min' (heq.image (fun j => remaining jobs pref j t))
    let sub := cands.filter (fun j => remaining jobs pref j t = best)
    have hsub : sub.Nonempty := by
      have hmem : best ∈ rems := Finset.min'_mem _ _
      obtain ⟨j, hjc, hjr⟩ := Finset.mem_image.mp hmem
      exact ⟨j, Finset.mem_filter.mpr ⟨hjc, hjr⟩⟩
    have hmin : sub.min' hsub ∈ sub := Finset.min'_mem _ _
    have hcand := (Finset.mem_filter.mp hmin).1
    exact (Finset.mem_filter.mp hcand).2
  next heq =>
    cases h

private theorem srpt_comp_gap_service_le {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job) (k : J) (T : Nat) :
    servedBefore (srptSchedule jobs) k T ≤ (jobs k).processing := by
  induction T with
  | zero =>
      simp only [servedBefore, Finset.range_zero, Finset.filter_empty,
        Finset.card_empty]
      exact Nat.zero_le _
  | succ T ih =>
      by_cases hslot : srptSchedule jobs T = some k
      · have hstep := srpt_svc_step_add (srptSchedule jobs) k T hslot
        have heq : srptSchedule jobs T =
            srptChoice jobs (srptPrefix jobs T) T := by
          simp [srptSchedule, srptPrefix]
        rw [heq] at hslot
        have hmem := srpt_svc_choice_mem jobs (srptPrefix jobs T) T k hslot
        have htrans := srpt_svc_served_prefix jobs k T
        have hlt : servedBefore (srptSchedule jobs) k T <
            (jobs k).processing := by
          have hpos := hmem.2
          simp only [remaining, htrans] at hpos
          omega
        omega
      · have hstep := srpt_svc_step_eq (srptSchedule jobs) k T hslot
        omega

private theorem srpt_comp_gap_busy {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job) (t : Nat) (j : J) :
    (jobs j).release ≤ t →
    servedBefore (srptSchedule jobs) j t < (jobs j).processing →
    srptSchedule jobs t ≠ none := by
  intro hrel hlt
  have heq : srptSchedule jobs t =
      srptChoice jobs (srptPrefix jobs t) t := by
    simp [srptSchedule, srptPrefix]
  rw [heq]
  have htrans := srpt_svc_served_prefix jobs j t
  have hrem : 0 < remaining jobs (srptPrefix jobs t) j t := by
    simp only [remaining, htrans]
    omega
  have hmem : j ∈ Finset.univ.filter (fun j =>
      (jobs j).release ≤ t ∧ 0 < remaining jobs (srptPrefix jobs t) j t) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrel, hrem⟩
  have hne : (Finset.univ.filter (fun j =>
      (jobs j).release ≤ t ∧ 0 < remaining jobs (srptPrefix jobs t) j t)).Nonempty :=
    ⟨j, hmem⟩
  intro h0
  simp only [srptChoice] at h0
  split at h0
  next heq2 =>
    cases h0
  next heq2 =>
    exact absurd hne heq2

private theorem srpt_comp_served_mono {J : Type u} [DecidableEq J]
    (sched : Nat → Option J) (j : J) {a b : Nat}
    (h : a ≤ b) :
    servedBefore sched j a ≤ servedBefore sched j b := by
  simp only [servedBefore]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ ((Finset.range_subset_range).mpr h))

private theorem srpt_comp_interval_card (R T : Nat) :
    ((Finset.range T).filter (fun s => R ≤ s)).card = T - R := by
  rw [Finset.range_eq_Ico, Finset.Ico_filter_le, Nat.card_Ico]
  omega

private theorem srpt_comp_cover_le {J : Type u} [DecidableEq J]
    (sched : Nat → Option J) (M T : Nat)
    (hcap : ∀ k : J, servedBefore sched k T ≤ M)
    (s : Finset J) :
    ((Finset.range T).filter
      (fun t => ∃ k, k ∈ s ∧ sched t = some k)).card ≤ s.card * M := by
  induction s using Finset.induction with
  | empty =>
      have hsub0 : (Finset.range T).filter
          (fun t => ∃ k, k ∈ (∅ : Finset J) ∧ sched t = some k) ⊆ ∅ := by
        intro t ht
        simp only [Finset.mem_filter] at ht
        obtain ⟨_, k, hmem, _⟩ := ht
        exact absurd hmem (Finset.notMem_empty k)
      have h0 := Finset.card_le_card hsub0
      rw [Finset.card_empty] at h0
      exact le_trans h0 (Nat.zero_le _)
  | insert a s' hnot ih =>
      have hsub2 : (Finset.range T).filter
            (fun t => ∃ k, k ∈ insert a s' ∧ sched t = some k)
          ⊆ (Finset.range T).filter
              (fun t => ∃ k, k ∈ s' ∧ sched t = some k)
            ∪ (Finset.range T).filter (fun t => sched t = some a) := by
        intro t ht
        simp only [Finset.mem_filter, Finset.mem_insert] at ht
        obtain ⟨htT, k, hk, hsch⟩ := ht
        rcases hk with rfl | hk
        · exact Finset.mem_union.mpr
            (Or.inr (Finset.mem_filter.mpr ⟨htT, hsch⟩))
        · exact Finset.mem_union.mpr
            (Or.inl (Finset.mem_filter.mpr ⟨htT, k, hk, hsch⟩))
      have hcard := Finset.card_le_card hsub2
      rw [Finset.card_union] at hcard
      have hB : ((Finset.range T).filter
          (fun t => sched t = some a)).card ≤ M := by
        have hserv : ((Finset.range T).filter
            (fun t => sched t = some a)).card
            = servedBefore sched a T := rfl
        rw [hserv]
        exact hcap a
      rw [Finset.card_insert_of_notMem hnot]
      have hdist : (s'.card + 1) * M = s'.card * M + M := by
        rw [Nat.add_mul, Nat.one_mul]
      rw [hdist]
      omega

private theorem srpt_gap_completes {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) :
    ∀ j, Completes jobs (srptSchedule jobs) j := by
  intro j
  set R := (jobs j).release with hRdef
  set M := Finset.univ.sup (fun k => (jobs k).processing) with hMdef
  set T := R + (Finset.univ : Finset J).card * M + 1 with hTdef
  suffices hdone : (jobs j).processing
      ≤ servedBefore (srptSchedule jobs) j T by
    simp only [Completes]
    exact ⟨T, hdone⟩
  by_contra hcon
  have hlt : servedBefore (srptSchedule jobs) j T
      < (jobs j).processing := lt_of_not_ge hcon
  have hbusy : ∀ t, R ≤ t → t < T → srptSchedule jobs t ≠ none := by
    intro t hRt htT
    have htT' : t ≤ T := by omega
    apply srpt_comp_gap_busy jobs t j
    · omega
    · calc servedBefore (srptSchedule jobs) j t
          ≤ servedBefore (srptSchedule jobs) j T :=
            srpt_comp_served_mono (srptSchedule jobs) j htT'
        _ < (jobs j).processing := hlt
  have hcap : ∀ k : J, servedBefore (srptSchedule jobs) k T ≤ M := by
    intro k
    have hsup : (jobs k).processing ≤ M :=
      Finset.le_sup (f := fun k => (jobs k).processing)
        (Finset.mem_univ k)
    exact le_trans (srpt_comp_gap_service_le jobs k T) hsup
  have hcover := srpt_comp_cover_le (srptSchedule jobs) M T hcap
    Finset.univ
  have hinterv := srpt_comp_interval_card R T
  have hsub : (Finset.range T).filter (fun s => R ≤ s)
      ⊆ (Finset.range T).filter
        (fun t => ∃ k, k ∈ (Finset.univ : Finset J) ∧
          srptSchedule jobs t = some k) := by
    intro t ht
    simp only [Finset.mem_filter] at ht ⊢
    obtain ⟨htT, hRt⟩ := ht
    refine ⟨htT, ?_⟩
    have hne := hbusy t hRt (Finset.mem_range.mp htT)
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists.mp hne
    exact ⟨k, Finset.mem_univ k, hk.symm⟩
  have hle : ((Finset.range T).filter (fun s => R ≤ s)).card
      ≤ (Finset.univ : Finset J).card * M :=
    le_trans (Finset.card_le_card hsub) hcover
  omega

private noncomputable def srpt_opt_completedCount {J : Type u} [Fintype J]
    [DecidableEq J] (jobs : J → Job) (sched : Nat → Option J) (t : Nat) : Nat :=
  (Finset.univ.filter (fun j => completionTime jobs sched j ≤ t)).card

private theorem srpt_cnt_gap_agree {J : Type u} [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) (s1 s2 : Nat → Option J) (j : J)
    (t : Nat) (h : ∀ s, s < t → s1 s = s2 s) :
    servedBefore s1 j t = servedBefore s2 j t ∧
      remaining jobs s1 j t = remaining jobs s2 j t := by
  have hserv : servedBefore s1 j t = servedBefore s2 j t := by
    simp only [servedBefore]
    congr 1
    ext s
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases hs : s < t
    · have hag := h s hs
      simp [hs, hag]
    · simp [hs]
  refine ⟨hserv, ?_⟩
  simp only [remaining, hserv]

private def srpt_swap_sched {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) (sched : Nat → Option J) (t s : Nat)
    (a b : J) (q : Nat) : Nat → Option J :=
  if sched s = some b ∧ t ≤ q ∧ 2 ≤ remaining jobs sched a s ∧
      servedBefore sched b t = (jobs b).processing then
    fun r =>
      if s ≤ r ∧ r < t ∧ sched r = some b ∧
          servedBefore sched b r - servedBefore sched b s <
            remaining jobs sched a s then some a
      else if t ≤ r ∧ sched r = some a ∧
          servedBefore sched a r - servedBefore sched a t <
            remaining jobs sched a s then some b
      else sched r
  else fun r => if r = s then sched q else if r = q then sched s else sched r

private theorem srpt_swap_valid {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) (sched : Nat → Option J)
    (hvalid : ValidSchedule jobs sched) (t s : Nat) (hs : s < t) (a b : J)
    (q : Nat) (hsq : s < q) (hqa : sched q = some a)
    (hrela : (jobs a).release ≤ s) (hrelb : (jobs b).release ≤ s) :
    ValidSchedule jobs (srpt_swap_sched jobs sched t s a b q) := by
  intro u j hu
  simp only [srpt_swap_sched] at hu
  by_cases hE : sched s = some b ∧ t ≤ q ∧ 2 ≤ remaining jobs sched a s ∧
      servedBefore sched b t = (jobs b).processing
  · rw [ite_eq_left hE] at hu
    by_cases h1 : s ≤ u ∧ u < t ∧ sched u = some b ∧
        servedBefore sched b u - servedBefore sched b s <
          remaining jobs sched a s
    · rw [ite_eq_left h1] at hu
      cases hu
      obtain ⟨hsu, -, -, -⟩ := h1
      omega
    · rw [ite_eq_right h1] at hu
      by_cases h2 : t ≤ u ∧ sched u = some a ∧
          servedBefore sched a u - servedBefore sched a t <
            remaining jobs sched a s
      · rw [ite_eq_left h2] at hu
        cases hu
        obtain ⟨htu, -, -⟩ := h2
        omega
      · rw [ite_eq_right h2] at hu
        exact hvalid u j hu
  · rw [ite_eq_right hE] at hu
    by_cases hus : u = s
    · rw [ite_eq_left hus] at hu
      rw [hqa] at hu
      cases hu
      omega
    · rw [ite_eq_right hus] at hu
      by_cases huq : u = q
      · rw [ite_eq_left huq] at hu
        have hrel := hvalid s j hu
        omega
      · rw [ite_eq_right huq] at hu
        exact hvalid u j hu

private theorem srpt_swap_agree {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) (sched : Nat → Option J) (t s : Nat)
    (hs : s < t) (a b : J) (q : Nat)
    (ha : srptSchedule jobs s = some a) (hb : sched s = some b)
    (hqa : sched q = some a) (hsq : s < q)
    (hpos : 0 < remaining jobs sched a s)
    (hag : ∀ r, r < s → sched r = srptSchedule jobs r) :
    ∀ r, r < s + 1 → srpt_swap_sched jobs sched t s a b q r =
      srptSchedule jobs r := by
  intro r hr
  simp only [srpt_swap_sched]
  by_cases hE : sched s = some b ∧ t ≤ q ∧ 2 ≤ remaining jobs sched a s ∧
      servedBefore sched b t = (jobs b).processing
  · rw [ite_eq_left hE]
    by_cases hrs : r = s
    · rw [hrs]
      have h1 : s ≤ s ∧ s < t ∧ sched s = some b ∧
          servedBefore sched b s - servedBefore sched b s <
            remaining jobs sched a s := by
        refine ⟨le_refl s, hs, hb, ?_⟩
        rw [Nat.sub_self]
        exact hpos
      rw [ite_eq_left h1]
      exact ha.symm
    · have hrs' : r < s := by omega
      have h1 : ¬ (s ≤ r ∧ r < t ∧ sched r = some b ∧
          servedBefore sched b r - servedBefore sched b s <
            remaining jobs sched a s) := by
        intro hcon
        obtain ⟨hsr, -, -, -⟩ := hcon
        omega
      rw [ite_eq_right h1]
      have h2 : ¬ (t ≤ r ∧ sched r = some a ∧
          servedBefore sched a r - servedBefore sched a t <
            remaining jobs sched a s) := by
        intro hcon
        obtain ⟨htr, -, -⟩ := hcon
        omega
      rw [ite_eq_right h2]
      exact hag r hrs'
  · rw [ite_eq_right hE]
    by_cases hrs : r = s
    · subst hrs
      rw [ite_eq_left rfl, hqa]
      exact ha.symm
    · rw [ite_eq_right hrs]
      have hrq : r ≠ q := by omega
      rw [ite_eq_right hrq]
      have hrs' : r < s := by omega
      exact hag r hrs'

private theorem srpt_scomp_swap_count {J : Type u} [DecidableEq J]
    (sched : Nat → Option J) (s q : Nat) (j : J)
    (U : Nat) (hsq : s ≠ q) (hsU : s < U) (hqU : q < U) :
    servedBefore (fun r => if r = s then sched q else
      if r = q then sched s else sched r) j U =
      servedBefore sched j U := by
  have hsR : s ∈ Finset.range U := Finset.mem_range.mpr hsU
  have hqR : q ∈ Finset.range U := Finset.mem_range.mpr hqU
  have hqRs : q ∈ (Finset.range U).erase s :=
    Finset.mem_erase.mpr ⟨Ne.symm hsq, hqR⟩
  have hR : insert s (insert q (((Finset.range U).erase s).erase q)) =
      Finset.range U := by
    have h2 := Finset.insert_erase hqRs
    have h1 := Finset.insert_erase hsR
    rw [← h2] at h1
    exact h1
  have hnq : q ∉ ((Finset.range U).erase s).erase q :=
    Finset.notMem_erase _ _
  have hsE : s ∉ ((Finset.range U).erase s).erase q := by
    intro h
    have h2 := Finset.erase_subset q ((Finset.range U).erase s) h
    exact Finset.notMem_erase s _ h2
  have hnqG : q ∉ (((Finset.range U).erase s).erase q).filter
      (fun r => sched r = some j) :=
    fun hmem => hnq (Finset.mem_of_mem_filter _ hmem)
  have hsG : s ∉ (((Finset.range U).erase s).erase q).filter
      (fun r => sched r = some j) :=
    fun hmem => hsE (Finset.mem_of_mem_filter _ hmem)
  have hFE : (((Finset.range U).erase s).erase q).filter
      (fun r => (if r = s then sched q else if r = q then sched s
        else sched r) = some j) =
      (((Finset.range U).erase s).erase q).filter
      (fun r => sched r = some j) := by
    apply Finset.filter_congr
    intro r hr
    have hr2 := Finset.mem_erase.mp hr
    have hr1 := Finset.mem_erase.mp hr2.2
    rw [ite_eq_right hr1.1, ite_eq_right hr2.1]
  simp only [servedBefore]
  rw [← hR]
  simp only [Finset.filter_insert]
  simp only [ite_eq_left trivial, ite_eq_right (Ne.symm hsq)]
  by_cases h1 : sched q = some j
  · by_cases h2 : sched s = some j
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h2, ite_eq_left h2]
      simp only [hFE]
    · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, ite_eq_right h2]
      simp only [Finset.card_insert_of_notMem hnqG,
        Finset.card_insert_of_notMem hsG, hFE]
  · by_cases h2 : sched s = some j
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, ite_eq_left h2]
      simp only [Finset.card_insert_of_notMem hnqG,
        Finset.card_insert_of_notMem hsG, hFE]
    · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, ite_eq_right h2]
      simp only [hFE]

private theorem srpt_scompa_gap_split {J : Type u} [DecidableEq J]
    (sched : Nat → Option J) (s : Nat) (b : J) (U : Nat)
    (hsU : s ≤ U) :
    servedBefore sched b U = servedBefore sched b s +
      ((Finset.range U).filter (fun r => s ≤ r ∧ sched r = some b)).card := by
  simp only [servedBefore]
  have hset : (Finset.range U).filter (fun r => sched r = some b) =
      (Finset.range s).filter (fun r => sched r = some b) ∪
        (Finset.range U).filter (fun r => s ≤ r ∧ sched r = some b) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    by_cases hU : r < U
    · simp only [hU, true_and]
      by_cases hrs : r < s
      · have hns : ¬ s ≤ r := by omega
        simp only [hrs, hns, true_and, false_and, or_false]
      · have hsr : s ≤ r := by omega
        simp only [hrs, hsr, false_and, true_and, false_or]
    · have hns : r < s → False := by omega
      simp only [hU, false_and, or_false]
      exact iff_of_false not_false (fun h => hns h.1)
  have hdisj : Disjoint ((Finset.range s).filter (fun r => sched r = some b))
      ((Finset.range U).filter (fun r => s ≤ r ∧ sched r = some b)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
    omega
  rw [hset, Finset.card_union_of_disjoint hdisj]

private theorem srpt_scompa_gap_rank {J : Type u} [DecidableEq J]
    (sched : Nat → Option J) (s : Nat) (b : J) (R : Nat) :
    ∀ U, s ≤ U → ((Finset.range U).filter (fun r => s ≤ r ∧ sched r = some b ∧
      servedBefore sched b r - servedBefore sched b s < R)).card =
    min R (((Finset.range U).filter
      (fun r => s ≤ r ∧ sched r = some b)).card) := by
  intro U
  induction U with
  | zero =>
      intro hsU
      have hs0 : s = 0 := by omega
      subst hs0
      simp only [Finset.range_zero, Finset.filter_empty, Finset.card_empty]
      rw [min_eq_right (Nat.zero_le R)]
  | succ U ih =>
      intro hsU
      by_cases hsU' : s ≤ U
      · have ihr := ih hsU'
        have hsplitU := srpt_scompa_gap_split sched s b U hsU'
        have hrank : servedBefore sched b U - servedBefore sched b s =
            ((Finset.range U).filter
              (fun r => s ≤ r ∧ sched r = some b)).card := by
          omega
        have hB : ((Finset.range (U + 1)).filter (fun r => s ≤ r ∧
            sched r = some b ∧ servedBefore sched b r -
              servedBefore sched b s < R)).card =
            ((Finset.range U).filter (fun r => s ≤ r ∧ sched r = some b ∧
              servedBefore sched b r - servedBefore sched b s <
                R)).card +
              (if s ≤ U ∧ sched U = some b ∧
                servedBefore sched b U - servedBefore sched b s < R
                then 1 else 0) := by
          simp only [Finset.range_add_one, Finset.filter_insert]
          by_cases hPU : s ≤ U ∧ sched U = some b ∧
              servedBefore sched b U - servedBefore sched b s < R
          · rw [ite_eq_left hPU]
            have hnot : U ∉ (Finset.range U).filter (fun r => s ≤ r ∧
                sched r = some b ∧ servedBefore sched b r -
                  servedBefore sched b s < R) := by
              intro hmem
              simp only [Finset.mem_filter, Finset.mem_range] at hmem
              omega
            rw [Finset.card_insert_of_notMem hnot, ite_eq_left hPU]
          · rw [ite_eq_right hPU, ite_eq_right hPU, Nat.add_zero]
        have hC : ((Finset.range (U + 1)).filter
            (fun r => s ≤ r ∧ sched r = some b)).card =
            ((Finset.range U).filter
              (fun r => s ≤ r ∧ sched r = some b)).card +
              (if s ≤ U ∧ sched U = some b then 1 else 0) := by
          simp only [Finset.range_add_one, Finset.filter_insert]
          by_cases hPU : s ≤ U ∧ sched U = some b
          · rw [ite_eq_left hPU]
            have hnot : U ∉ (Finset.range U).filter
                (fun r => s ≤ r ∧ sched r = some b) := by
              intro hmem
              simp only [Finset.mem_filter, Finset.mem_range] at hmem
              omega
            rw [Finset.card_insert_of_notMem hnot, ite_eq_left hPU]
          · rw [ite_eq_right hPU, ite_eq_right hPU, Nat.add_zero]
        rw [hB, hC, hrank, ihr]
        by_cases hUb : sched U = some b
        · by_cases hCR : ((Finset.range U).filter
              (fun r => s ≤ r ∧ sched r = some b)).card < R
          · have e1 : s ≤ U ∧ sched U = some b ∧
                ((Finset.range U).filter
                  (fun r => s ≤ r ∧ sched r = some b)).card < R :=
              ⟨hsU', hUb, hCR⟩
            have e2 : s ≤ U ∧ sched U = some b := ⟨hsU', hUb⟩
            rw [ite_eq_left e1, ite_eq_left e2]
            have m1 : min R (((Finset.range U).filter
                (fun r => s ≤ r ∧ sched r = some b)).card) =
                ((Finset.range U).filter
                (fun r => s ≤ r ∧ sched r = some b)).card :=
              min_eq_right (le_of_lt hCR)
            have m2 : min R (((Finset.range U).filter
                (fun r => s ≤ r ∧ sched r = some b)).card + 1) =
                ((Finset.range U).filter
                (fun r => s ≤ r ∧ sched r = some b)).card + 1 :=
              min_eq_right (by omega)
            rw [m1, m2]
          · have e1 : ¬ (s ≤ U ∧ sched U = some b ∧
                ((Finset.range U).filter
                  (fun r => s ≤ r ∧ sched r = some b)).card < R) :=
              fun h => hCR h.2.2
            have e2 : s ≤ U ∧ sched U = some b := ⟨hsU', hUb⟩
            rw [ite_eq_right e1, ite_eq_left e2]
            have m1 : min R (((Finset.range U).filter
                (fun r => s ≤ r ∧ sched r = some b)).card) = R :=
              min_eq_left (by omega)
            have m2 : min R (((Finset.range U).filter
                (fun r => s ≤ r ∧ sched r = some b)).card + 1) = R :=
              min_eq_left (by omega)
            rw [m1, m2, Nat.add_zero]
        · have e1 : ¬ (s ≤ U ∧ sched U = some b ∧
              ((Finset.range U).filter
                (fun r => s ≤ r ∧ sched r = some b)).card < R) :=
            fun h => hUb h.2.1
          have e2 : ¬ (s ≤ U ∧ sched U = some b) := fun h => hUb h.2
          rw [ite_eq_right e1, ite_eq_right e2, Nat.add_zero, Nat.add_zero]
      · have hsU1 : s = U + 1 := by omega
        subst hsU1
        have hempty1 : (Finset.range (U + 1)).filter (fun r => U + 1 ≤ r ∧
            sched r = some b ∧ servedBefore sched b r -
              servedBefore sched b (U + 1) < R) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr
          omega
        have hempty2 : (Finset.range (U + 1)).filter
            (fun r => U + 1 ≤ r ∧ sched r = some b) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr
          omega
        rw [hempty1, hempty2, Finset.card_empty]
        rw [min_eq_right (Nat.zero_le R)]

private theorem srpt_scompa_gap_choice_min {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job)
    (pref : Nat → Option J) (t : Nat) (a c : J)
    (hch : srptChoice jobs pref t = some a)
    (hcmem : (jobs c).release ≤ t ∧ 0 < remaining jobs pref c t) :
    remaining jobs pref a t ≤ remaining jobs pref c t := by
  simp only [srptChoice] at hch
  split at hch
  next heq =>
    cases hch
    let cands := Finset.univ.filter
      (fun j => (jobs j).release ≤ t ∧ 0 < remaining jobs pref j t)
    let rems := cands.image (fun j => remaining jobs pref j t)
    let best := rems.min' (heq.image (fun j => remaining jobs pref j t))
    let sub := cands.filter (fun j => remaining jobs pref j t = best)
    have hsub : sub.Nonempty := by
      have hmem : best ∈ rems := Finset.min'_mem _ _
      obtain ⟨j, hjc, hjr⟩ := Finset.mem_image.mp hmem
      exact ⟨j, Finset.mem_filter.mpr ⟨hjc, hjr⟩⟩
    have hmin : sub.min' hsub ∈ sub := Finset.min'_mem _ _
    have ha_eq : remaining jobs pref (sub.min' hsub) t = best :=
      (Finset.mem_filter.mp hmin).2
    have hc_mem : c ∈ cands :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcmem.1, hcmem.2⟩
    have hc_img : remaining jobs pref c t ∈ rems :=
      Finset.mem_image_of_mem _ hc_mem
    have hle : best ≤ remaining jobs pref c t :=
      Finset.min'_le _ _ hc_img
    exact le_trans ha_eq.le hle
  next heq =>
    cases hch

private theorem srpt_scomp_gap_a {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job)
    (sched : Nat → Option J) (hvalid : ValidSchedule jobs sched)
    (t s : Nat) (hs : s < t)
    (hne : sched s ≠ srptSchedule jobs s)
    (hserv : ∀ j, servedBefore sched j s =
      servedBefore (srptSchedule jobs) j s)
    (a b : J) (q : Nat) (ha : srptSchedule jobs s = some a)
    (hmin : ∀ r, r < q → s < r → sched r ≠ some a)
    (hE : sched s = some b ∧ t ≤ q ∧ 2 ≤ remaining jobs sched a s ∧
      servedBefore sched b t = (jobs b).processing) :
    Completes jobs (srpt_swap_sched jobs sched t s a b q) a := by
  have hss := hE.1
  have htq := hE.2.1
  have hbt := hE.2.2.2
  have hab : a ≠ b := fun hcon => hne (by rw [hss, ha, hcon])
  have hnoa : ∀ r, s ≤ r → r < t → sched r ≠ some a := by
    intro r hsr hrt
    rcases lt_or_eq_of_le hsr with hlt | heq
    · exact hmin r (by omega) hlt
    · rw [← heq, hss]
      exact fun h => hab (Option.some_inj.mp h).symm
  have hpt : ∀ r, r < t →
      ((srpt_swap_sched jobs sched t s a b q r = some a) ↔
        ((r < s ∧ sched r = some a) ∨
          (s ≤ r ∧ sched r = some b ∧
            servedBefore sched b r - servedBefore sched b s <
              remaining jobs sched a s))) := by
    intro r hrt
    simp only [srpt_swap_sched]
    rw [ite_eq_left hE]
    by_cases h1 : s ≤ r ∧ r < t ∧ sched r = some b ∧
        servedBefore sched b r - servedBefore sched b s <
          remaining jobs sched a s
    · rw [ite_eq_left h1]
      constructor
      · intro _
        exact Or.inr ⟨h1.1, h1.2.2.1, h1.2.2.2⟩
      · intro _
        rfl
    · rw [ite_eq_right h1]
      by_cases h2 : t ≤ r ∧ sched r = some a ∧
          servedBefore sched a r - servedBefore sched a t <
            remaining jobs sched a s
      · obtain ⟨htr, -, -⟩ := h2
        have hcon : False := by omega
        exact False.elim hcon
      · rw [ite_eq_right h2]
        constructor
        · intro hsa
          rcases lt_or_ge r s with hrs | hsr
          · exact Or.inl ⟨hrs, hsa⟩
          · exact False.elim (hnoa r hsr hrt hsa)
        · intro hdis
          rcases hdis with ⟨hrs, hsa⟩ | ⟨hsr, hsb, hrank⟩
          · exact hsa
          · exact False.elim (h1 ⟨hsr, hrt, hsb, hrank⟩)
  have hsplit : servedBefore (srpt_swap_sched jobs sched t s a b q) a t =
      servedBefore sched a s +
        ((Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b ∧
          servedBefore sched b r - servedBefore sched b s <
            remaining jobs sched a s)).card := by
    have hsw : servedBefore (srpt_swap_sched jobs sched t s a b q) a t =
        ((Finset.range t).filter
          (fun r => srpt_swap_sched jobs sched t s a b q r = some a)).card := rfl
    have hsa : servedBefore sched a s =
        ((Finset.range s).filter (fun r => sched r = some a)).card := rfl
    rw [hsw, hsa]
    have hset : (Finset.range t).filter
          (fun r => srpt_swap_sched jobs sched t s a b q r = some a) =
        (Finset.range s).filter (fun r => sched r = some a) ∪
          (Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b ∧
            servedBefore sched b r - servedBefore sched b s <
              remaining jobs sched a s) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
      by_cases hrt : r < t
      · have hiff := hpt r hrt
        simp only [hrt, true_and]
        exact hiff
      · have hcon : r < s → False := by omega
        simp only [hrt, false_and, or_false]
        exact iff_of_false not_false (fun h => hcon h.1)
    have hdisj : Disjoint ((Finset.range s).filter (fun r => sched r = some a))
        ((Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b ∧
          servedBefore sched b r - servedBefore sched b s <
            remaining jobs sched a s)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
      omega
    rw [hset, Finset.card_union_of_disjoint hdisj]
  have hrank := srpt_scompa_gap_rank sched s b
    (remaining jobs sched a s) t (le_of_lt hs)
  have hsplitB := srpt_scompa_gap_split sched s b t (le_of_lt hs)
  have hsb_lt : servedBefore sched b s < (jobs b).processing := by
    have h1 : servedBefore sched b s ≤
        servedBefore sched b (s + 1) :=
      srpt_comp_served_mono sched b (by omega)
    have h2 : servedBefore sched b (s + 1) =
        servedBefore sched b s + 1 :=
      srpt_svc_step_add sched b s hss
    have h3 : servedBefore sched b (s + 1) ≤
        servedBefore sched b t :=
      srpt_comp_served_mono sched b (by omega)
    omega
  have hmemB : (jobs b).release ≤ s ∧
      0 < remaining jobs (srptPrefix jobs s) b s := by
    refine ⟨hvalid s b hss, ?_⟩
    have htr := srpt_svc_served_prefix jobs b s
    have hsa := hserv b
    simp only [remaining]
    omega
  have heq : srptSchedule jobs s =
      srptChoice jobs (srptPrefix jobs s) s := by
    simp [srptSchedule, srptPrefix]
  have hch : srptChoice jobs (srptPrefix jobs s) s = some a := by
    rw [← heq, ha]
  have hmin_le : remaining jobs sched a s ≤ remaining jobs sched b s := by
    have hmin_pref := srpt_scompa_gap_choice_min jobs (srptPrefix jobs s) s
      a b hch hmemB
    have htra := srpt_svc_served_prefix jobs a s
    have htrb := srpt_svc_served_prefix jobs b s
    have hsaa := hserv a
    have hsba := hserv b
    simp only [remaining] at hmin_pref ⊢
    omega
  have hRK : remaining jobs sched a s ≤
      ((Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b)).card := by
    simp only [remaining] at hmin_le ⊢
    omega
  have hminEq : min (remaining jobs sched a s)
      (((Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b)).card) =
      remaining jobs sched a s :=
    min_eq_left hRK
  simp only [Completes]
  refine ⟨t, ?_⟩
  rw [hsplit, hrank, hminEq]
  simp only [remaining]
  omega

private theorem srpt_scomp_gap_b {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job)
    (sched : Nat → Option J) (hvalid : ValidSchedule jobs sched)
    (hcomp : ∀ j, Completes jobs sched j) (t s : Nat) (hs : s < t)
    (hne : sched s ≠ srptSchedule jobs s)
    (hserv : ∀ j, servedBefore sched j s =
      servedBefore (srptSchedule jobs) j s)
    (a b : J) (q : Nat) (ha : srptSchedule jobs s = some a)
    (hmin : ∀ r, r < q → s < r → sched r ≠ some a)
    (hE : sched s = some b ∧ t ≤ q ∧ 2 ≤ remaining jobs sched a s ∧
      servedBefore sched b t = (jobs b).processing) :
    Completes jobs (srpt_swap_sched jobs sched t s a b q) b := by
  have hss := hE.1
  have htq := hE.2.1
  have hbt := hE.2.2.2
  have hab : a ≠ b := fun hcon => hne (by rw [hss, ha, hcon])
  obtain ⟨Ta, hTa⟩ := hcomp a
  obtain ⟨Tb, hTb⟩ := hcomp b
  set U := max t (max Ta Tb) with hUdef
  have htU : t ≤ U := by rw [hUdef]; exact Nat.le_max_left _ _
  have hTaU : Ta ≤ U := by
    rw [hUdef]
    exact le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hTbU : Tb ≤ U := by
    rw [hUdef]
    exact le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hsU : s ≤ U := by omega
  have hnoa : ∀ r, s ≤ r → r < t → sched r ≠ some a := by
    intro r hsr hrt
    rcases lt_or_eq_of_le hsr with hlt | heq
    · exact hmin r (by omega) hlt
    · rw [← heq, hss]
      exact fun h => hab (Option.some_inj.mp h).symm
  have hsb_lt : servedBefore sched b s < (jobs b).processing := by
    have h1 : servedBefore sched b s ≤
        servedBefore sched b (s + 1) :=
      srpt_comp_served_mono sched b (by omega)
    have h2 : servedBefore sched b (s + 1) =
        servedBefore sched b s + 1 :=
      srpt_svc_step_add sched b s hss
    have h3 : servedBefore sched b (s + 1) ≤
        servedBefore sched b t :=
      srpt_comp_served_mono sched b (by omega)
    omega
  have hmemB : (jobs b).release ≤ s ∧
      0 < remaining jobs (srptPrefix jobs s) b s := by
    refine ⟨hvalid s b hss, ?_⟩
    have htr := srpt_svc_served_prefix jobs b s
    have hsa := hserv b
    simp only [remaining]
    omega
  have heq : srptSchedule jobs s =
      srptChoice jobs (srptPrefix jobs s) s := by
    simp [srptSchedule, srptPrefix]
  have hch : srptChoice jobs (srptPrefix jobs s) s = some a := by
    rw [← heq, ha]
  have hmin_le : remaining jobs sched a s ≤ remaining jobs sched b s := by
    have hmin_pref := srpt_scompa_gap_choice_min jobs (srptPrefix jobs s) s
      a b hch hmemB
    have htra := srpt_svc_served_prefix jobs a s
    have htrb := srpt_svc_served_prefix jobs b s
    have hsaa := hserv a
    have hsba := hserv b
    simp only [remaining] at hmin_pref ⊢
    omega
  have hagree : ∀ r, r < s →
      srpt_swap_sched jobs sched t s a b q r = sched r := by
    intro r hrs
    simp only [srpt_swap_sched]
    rw [ite_eq_left hE]
    have h1 : ¬ (s ≤ r ∧ r < t ∧ sched r = some b ∧
        servedBefore sched b r - servedBefore sched b s <
          remaining jobs sched a s) := by
      intro h
      have hsr := h.1
      omega
    rw [ite_eq_right h1]
    have h2 : ¬ (t ≤ r ∧ sched r = some a ∧
        servedBefore sched a r - servedBefore sched a t <
          remaining jobs sched a s) := by
      intro h
      have htr := h.1
      omega
    rw [ite_eq_right h2]
  have hpt_mid : ∀ r, s ≤ r → r < t →
      ((srpt_swap_sched jobs sched t s a b q r = some b) ↔
        (sched r = some b ∧ remaining jobs sched a s ≤
          servedBefore sched b r - servedBefore sched b s)) := by
    intro r hsr hrt
    simp only [srpt_swap_sched]
    rw [ite_eq_left hE]
    by_cases h1 : s ≤ r ∧ r < t ∧ sched r = some b ∧
        servedBefore sched b r - servedBefore sched b s <
          remaining jobs sched a s
    · rw [ite_eq_left h1]
      have hleft : ¬ (some a = some b) :=
        fun h => hab (Option.some_inj.mp h)
      have hright : ¬ (sched r = some b ∧ remaining jobs sched a s ≤
          servedBefore sched b r - servedBefore sched b s) := by
        intro h
        have hle := h.2
        have hlt := h1.2.2.2
        omega
      exact iff_of_false hleft hright
    · rw [ite_eq_right h1]
      have h2 : ¬ (t ≤ r ∧ sched r = some a ∧
          servedBefore sched a r - servedBefore sched a t <
            remaining jobs sched a s) := by
        intro h
        have htr := h.1
        omega
      rw [ite_eq_right h2]
      by_cases hsb : sched r = some b
      · simp only [hsb, true_and]
        have hle : remaining jobs sched a s ≤
            servedBefore sched b r - servedBefore sched b s := by
          by_cases hle : remaining jobs sched a s ≤
              servedBefore sched b r - servedBefore sched b s
          · exact hle
          · exact False.elim (h1 ⟨hsr, hrt, hsb, by omega⟩)
        exact iff_of_true trivial hle
      · simp [hsb]
  have hpt_hi : ∀ r, t ≤ r →
      ((srpt_swap_sched jobs sched t s a b q r = some b) ↔
        (sched r = some b ∨ (sched r = some a ∧
          servedBefore sched a r - servedBefore sched a t <
            remaining jobs sched a s))) := by
    intro r htr
    simp only [srpt_swap_sched]
    rw [ite_eq_left hE]
    have h1 : ¬ (s ≤ r ∧ r < t ∧ sched r = some b ∧
        servedBefore sched b r - servedBefore sched b s <
          remaining jobs sched a s) := by
      intro h
      have hrt := h.2.1
      omega
    rw [ite_eq_right h1]
    by_cases h2 : t ≤ r ∧ sched r = some a ∧
        servedBefore sched a r - servedBefore sched a t <
          remaining jobs sched a s
    · rw [ite_eq_left h2]
      constructor
      · intro _
        exact Or.inr ⟨h2.2.1, h2.2.2⟩
      · intro _
        rfl
    · rw [ite_eq_right h2]
      constructor
      · intro h
        exact Or.inl h
      · intro h
        rcases h with h | h
        · exact h
        · exact False.elim (h2 ⟨htr, h.1, h.2⟩)
  have hswapS : servedBefore
      (srpt_swap_sched jobs sched t s a b q) b s =
      servedBefore sched b s := by
    simp only [servedBefore]
    congr 1
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases hr : r < s
    · simp [hr, hagree r hr]
    · simp [hr]
  have hsplitSwap := srpt_scompa_gap_split
    (srpt_swap_sched jobs sched t s a b q) s b U hsU
  have hsetM : (Finset.range U).filter
      (fun r => s ≤ r ∧ srpt_swap_sched jobs sched t s a b q r = some b) =
      (Finset.range t).filter
        (fun r => s ≤ r ∧ srpt_swap_sched jobs sched t s a b q r = some b) ∪
      (Finset.range U).filter
        (fun r => t ≤ r ∧ srpt_swap_sched jobs sched t s a b q r = some b) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    by_cases hrU : r < U
    · simp only [hrU, true_and]
      by_cases hrt : r < t
      · simp only [hrt, true_and]
        constructor
        · intro h
          exact Or.inl h
        · intro h
          rcases h with h | h
          · exact h
          · have htr := h.1
            exact ⟨by omega, h.2⟩
      · simp only [hrt, false_and, false_or]
        constructor
        · intro h
          exact ⟨by omega, h.2⟩
        · intro h
          have htr := h.1
          exact ⟨by omega, h.2⟩
    · have hcon : r < t → False := by
        intro h
        omega
      simp only [hrU, false_and, or_false]
      exact iff_of_false not_false (fun h => hcon h.1)
  have hdisjM : Disjoint
      ((Finset.range t).filter
        (fun r => s ≤ r ∧ srpt_swap_sched jobs sched t s a b q r = some b))
      ((Finset.range U).filter
        (fun r => t ≤ r ∧ srpt_swap_sched jobs sched t s a b q r = some b)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
    have hrt := hr1.1
    have htr := hr2.2.1
    omega
  have hM : ((Finset.range U).filter
      (fun r => s ≤ r ∧ srpt_swap_sched jobs sched t s a b q r = some b)).card =
      ((Finset.range t).filter
        (fun r => s ≤ r ∧ srpt_swap_sched jobs sched t s a b q r = some b)).card +
      ((Finset.range U).filter
        (fun r => t ≤ r ∧ srpt_swap_sched jobs sched t s a b q r = some b)).card := by
    rw [hsetM, Finset.card_union_of_disjoint hdisjM]
  have hM1 : ((Finset.range t).filter
      (fun r => s ≤ r ∧ srpt_swap_sched jobs sched t s a b q r = some b)).card =
      ((Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b ∧
        remaining jobs sched a s ≤
          servedBefore sched b r - servedBefore sched b s)).card := by
    congr 1
    apply Finset.filter_congr
    intro r hr
    simp only [Finset.mem_range] at hr
    by_cases hsr : s ≤ r
    · simp only [hsr, true_and]
      exact hpt_mid r hsr hr
    · simp [hsr]
  have hsetM2 : (Finset.range U).filter
      (fun r => t ≤ r ∧ srpt_swap_sched jobs sched t s a b q r = some b) =
      (Finset.range U).filter (fun r => t ≤ r ∧ sched r = some b) ∪
      (Finset.range U).filter (fun r => t ≤ r ∧ sched r = some a ∧
        servedBefore sched a r - servedBefore sched a t <
          remaining jobs sched a s) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    by_cases hrU : r < U
    · simp only [hrU, true_and]
      by_cases htr : t ≤ r
      · simp only [htr, true_and]
        exact hpt_hi r htr
      · simp [htr]
    · simp [hrU]
  have hdisjM2 : Disjoint
      ((Finset.range U).filter (fun r => t ≤ r ∧ sched r = some b))
      ((Finset.range U).filter (fun r => t ≤ r ∧ sched r = some a ∧
        servedBefore sched a r - servedBefore sched a t <
          remaining jobs sched a s)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
    have hcon : a = b :=
      Option.some_inj.mp (hr2.2.2.1.symm.trans hr1.2.2)
    exact absurd hcon hab
  have hM2 : ((Finset.range U).filter
      (fun r => t ≤ r ∧ srpt_swap_sched jobs sched t s a b q r = some b)).card =
      ((Finset.range U).filter
        (fun r => t ≤ r ∧ sched r = some b)).card +
      ((Finset.range U).filter (fun r => t ≤ r ∧ sched r = some a ∧
        servedBefore sched a r - servedBefore sched a t <
          remaining jobs sched a s)).card := by
    rw [hsetM2, Finset.card_union_of_disjoint hdisjM2]
  have hsetH : (Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b) =
      (Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b ∧
        servedBefore sched b r - servedBefore sched b s <
          remaining jobs sched a s) ∪
      (Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b ∧
        remaining jobs sched a s ≤
          servedBefore sched b r - servedBefore sched b s) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    by_cases hrU : r < t
    · simp only [hrU, true_and]
      by_cases hP : s ≤ r ∧ sched r = some b
      · obtain ⟨hsr, hsb⟩ := hP
        simp only [hsr, hsb, true_and]
        exact iff_of_true trivial (by omega)
      · have h1 : ¬ (s ≤ r ∧ sched r = some b ∧
            servedBefore sched b r - servedBefore sched b s <
              remaining jobs sched a s) := fun h => hP ⟨h.1, h.2.1⟩
        have h2 : ¬ (s ≤ r ∧ sched r = some b ∧
            remaining jobs sched a s ≤
              servedBefore sched b r - servedBefore sched b s) :=
          fun h => hP ⟨h.1, h.2.1⟩
        simp [hP, h1, h2]
    · simp [hrU]
  have hdisjH : Disjoint
      ((Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b ∧
        servedBefore sched b r - servedBefore sched b s <
          remaining jobs sched a s))
      ((Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b ∧
        remaining jobs sched a s ≤
          servedBefore sched b r - servedBefore sched b s)) := by
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
    have hlt := hr1.2.2.2
    have hle := hr2.2.2.2
    omega
  have hmid : ((Finset.range t).filter
        (fun r => s ≤ r ∧ sched r = some b)).card =
      ((Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b ∧
        servedBefore sched b r - servedBefore sched b s <
          remaining jobs sched a s)).card +
      ((Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b ∧
        remaining jobs sched a s ≤
          servedBefore sched b r - servedBefore sched b s)).card := by
    rw [hsetH, Finset.card_union_of_disjoint hdisjH]
  have hrank := srpt_scompa_gap_rank sched s b
    (remaining jobs sched a s) t (le_of_lt hs)
  have hsplitB := srpt_scompa_gap_split sched s b t (le_of_lt hs)
  have hRK : remaining jobs sched a s ≤
      ((Finset.range t).filter
        (fun r => s ≤ r ∧ sched r = some b)).card := by
    simp only [remaining] at hmin_le ⊢
    omega
  have hminEq : min (remaining jobs sched a s)
      (((Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b)).card) =
      remaining jobs sched a s :=
    min_eq_left hRK
  have hloss : ((Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b ∧
      servedBefore sched b r - servedBefore sched b s <
        remaining jobs sched a s)).card = remaining jobs sched a s := by
    rw [hrank, hminEq]
  have hsplitA0 := srpt_scompa_gap_split sched s a t (le_of_lt hs)
  have hemptyA : (Finset.range t).filter
      (fun r => s ≤ r ∧ sched r = some a) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨hrt, hsr, hsa⟩ := hr
    exact hnoa r hsr hrt hsa
  have hAT : servedBefore sched a t = servedBefore sched a s := by
    rw [hsplitA0, hemptyA, Finset.card_empty, Nat.add_zero]
  have hsplitA := srpt_scompa_gap_split sched t a U htU
  have hmonoA := srpt_comp_served_mono sched a hTaU
  have hRKA : remaining jobs sched a s ≤
      ((Finset.range U).filter
        (fun r => t ≤ r ∧ sched r = some a)).card := by
    simp only [remaining]
    omega
  have hrankA := srpt_scompa_gap_rank sched t a
    (remaining jobs sched a s) U htU
  have hminEqA : min (remaining jobs sched a s)
      (((Finset.range U).filter (fun r => t ≤ r ∧ sched r = some a)).card) =
      remaining jobs sched a s :=
    min_eq_left hRKA
  have hgains : ((Finset.range U).filter (fun r => t ≤ r ∧ sched r = some a ∧
      servedBefore sched a r - servedBefore sched a t <
        remaining jobs sched a s)).card = remaining jobs sched a s := by
    rw [hrankA, hminEqA]
  have hsplitT := srpt_scompa_gap_split sched t b U htU
  have hsplitS := srpt_scompa_gap_split sched s b t (le_of_lt hs)
  have hmonoB := srpt_comp_served_mono sched b hTbU
  have hfinal : servedBefore
      (srpt_swap_sched jobs sched t s a b q) b U =
      servedBefore sched b U := by
    omega
  simp only [Completes]
  refine ⟨U, ?_⟩
  omega

private theorem srpt_swap_gap_completes {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job)
    (sched : Nat → Option J) (hvalid : ValidSchedule jobs sched)
    (hcomp : ∀ j, Completes jobs sched j) (t s : Nat) (hs : s < t)
    (_hag : ∀ r, r < s → sched r = srptSchedule jobs r)
    (hne : sched s ≠ srptSchedule jobs s)
    (hserv : ∀ j, servedBefore sched j s =
      servedBefore (srptSchedule jobs) j s)
    (a b : J) (q : Nat) (ha : srptSchedule jobs s = some a)
    (_hqa : sched q = some a) (hsq : s < q)
    (hmin : ∀ r, r < q → s < r → sched r ≠ some a) :
    ∀ j, Completes jobs (srpt_swap_sched jobs sched t s a b q) j := by
  intro j
  by_cases hE : sched s = some b ∧ t ≤ q ∧ 2 ≤ remaining jobs sched a s ∧
      servedBefore sched b t = (jobs b).processing
  · by_cases hja : j = a
    · rw [hja]
      exact srpt_scomp_gap_a jobs sched hvalid t s hs hne hserv
        a b q ha hmin hE
    · by_cases hjb : j = b
      · rw [hjb]
        exact srpt_scomp_gap_b jobs sched hvalid hcomp t s hs hne hserv
          a b q ha hmin hE
      · have ha' : some a ≠ some j :=
          fun h => hja (Option.some_inj.mp h).symm
        have hb' : some b ≠ some j :=
          fun h => hjb (Option.some_inj.mp h).symm
        have hpt : ∀ r, (srpt_swap_sched jobs sched t s a b q r = some j) ↔
            (sched r = some j) := by
          intro r
          simp only [srpt_swap_sched]
          rw [ite_eq_left hE]
          by_cases h1 : s ≤ r ∧ r < t ∧ sched r = some b ∧
              servedBefore sched b r - servedBefore sched b s <
                remaining jobs sched a s
          · rw [ite_eq_left h1]
            have hb'' : ¬ sched r = some j := by
              rw [h1.2.2.1]
              exact hb'
            exact iff_of_false ha' hb''
          · rw [ite_eq_right h1]
            by_cases h2 : t ≤ r ∧ sched r = some a ∧
                servedBefore sched a r - servedBefore sched a t <
                  remaining jobs sched a s
            · rw [ite_eq_left h2]
              have ha'' : ¬ sched r = some j := by
                rw [h2.2.1]
                exact ha'
              exact iff_of_false hb' ha''
            · rw [ite_eq_right h2]
        have hservU : ∀ U, servedBefore
            (srpt_swap_sched jobs sched t s a b q) j U =
            servedBefore sched j U := by
          intro U
          simp only [servedBefore]
          congr 1
          ext r
          simp only [Finset.mem_filter, Finset.mem_range]
          by_cases hr : r < U
          · simp [hr, hpt r]
          · simp [hr]
        obtain ⟨T, hT⟩ := hcomp j
        have heqT := hservU T
        simp only [Completes]
        exact ⟨T, by rw [heqT]; exact hT⟩
  · simp only [srpt_swap_sched]
    rw [ite_eq_right hE]
    simp only [Completes]
    obtain ⟨T, hT⟩ := hcomp j
    refine ⟨max T (q + 1), ?_⟩
    have hqU : q < max T (q + 1) := by
      have h1 := Nat.le_max_right T (q + 1)
      omega
    have hsU : s < max T (q + 1) := by
      have h1 := Nat.le_max_right T (q + 1)
      omega
    have heq := srpt_scomp_swap_count sched s q j (max T (q + 1))
      (by omega) hsU hqU
    have hTU : T ≤ max T (q + 1) := Nat.le_max_left T (q + 1)
    have hmono := srpt_comp_served_mono sched j hTU
    omega

private theorem srpt_scount_attain {J : Type u} [DecidableEq J]
    (jobs : J → Job) (sch : Nat → Option J) (j : J) (t : Nat)
    (h : Completes jobs sch j) :
    completionTime jobs sch j ≤ t ↔
      (jobs j).processing ≤ servedBefore sch j t := by
  constructor
  · intro hle
    have hatt : (jobs j).processing ≤
        servedBefore sch j (completionTime jobs sch j) := by
      simp only [Completes] at h
      simp only [completionTime, dite_eq_left h]
      exact Nat.find_spec h
    exact le_trans hatt (srpt_comp_served_mono sch j hle)
  · intro hle
    simp only [Completes] at h
    simp only [completionTime, dite_eq_left h]
    exact Nat.find_min' h hle

private theorem srpt_scount_trade {J : Type u} [Fintype J] [DecidableEq J]
    (jobs : J → Job) (sch sch' : Nat → Option J) (t : Nat)
    (a L : J) (hne : a ≠ L)
    (haS : ¬ completionTime jobs sch a ≤ t)
    (haW : completionTime jobs sch' a ≤ t)
    (hLS : completionTime jobs sch L ≤ t)
    (hLW : ¬ completionTime jobs sch' L ≤ t)
    (hoth : ∀ j, j ≠ a → j ≠ L →
      (completionTime jobs sch' j ≤ t ↔ completionTime jobs sch j ≤ t)) :
    srpt_opt_completedCount jobs sch t ≤
      srpt_opt_completedCount jobs sch' t := by
  have hbmem : L ∈ Finset.univ.filter
      (fun j => completionTime jobs sch j ≤ t) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hLS
  have hanot : a ∉ (Finset.univ.filter
      (fun j => completionTime jobs sch j ≤ t)).erase L := by
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and]
    intro hcon
    exact haS hcon.2
  have hSeq : Finset.univ.filter (fun j => completionTime jobs sch' j ≤ t) =
      insert a ((Finset.univ.filter
        (fun j => completionTime jobs sch j ≤ t)).erase L) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_erase]
    by_cases hja : j = a
    · subst hja
      simp [haW]
    · by_cases hjL : j = L
      · subst hjL
        simp [hja, hLW]
      · have hiff := hoth j hja hjL
        simp [hja, hjL, hiff]
  have hcard : (Finset.univ.filter
      (fun j => completionTime jobs sch' j ≤ t)).card =
      (Finset.univ.filter (fun j => completionTime jobs sch j ≤ t)).card := by
    rw [hSeq, Finset.card_insert_of_notMem hanot,
      Finset.card_erase_of_mem hbmem]
    have hpos : 0 < (Finset.univ.filter
        (fun j => completionTime jobs sch j ≤ t)).card :=
      Finset.card_pos.mpr ⟨L, hbmem⟩
    omega
  unfold srpt_opt_completedCount
  rw [hcard]

private theorem srpt_swap_gap_count {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job)
    (sched : Nat → Option J) (hvalid : ValidSchedule jobs sched)
    (hcomp : ∀ j, Completes jobs sched j) (t s : Nat) (hs : s < t)
    (hag : ∀ r, r < s → sched r = srptSchedule jobs r)
    (hne : sched s ≠ srptSchedule jobs s)
    (hserv : ∀ j, servedBefore sched j s =
      servedBefore (srptSchedule jobs) j s)
    (a b : J) (q : Nat) (ha : srptSchedule jobs s = some a)
    (hqa : sched q = some a) (hsq : s < q)
    (hmin : ∀ r, r < q → s < r → sched r ≠ some a)
    (hsbnd : sched s = some b ∨ sched s = none) :
    srpt_opt_completedCount jobs sched t ≤
      srpt_opt_completedCount jobs
        (srpt_swap_sched jobs sched t s a b q) t := by
  have hcompW : ∀ j, Completes jobs
      (srpt_swap_sched jobs sched t s a b q) j :=
    srpt_swap_gap_completes jobs sched hvalid hcomp t s hs hag hne hserv
      a b q ha hqa hsq hmin
  have hiffS : ∀ j, completionTime jobs sched j ≤ t ↔
      (jobs j).processing ≤ servedBefore sched j t :=
    fun j => srpt_scount_attain jobs sched j t (hcomp j)
  have hiffW : ∀ j, completionTime jobs
      (srpt_swap_sched jobs sched t s a b q) j ≤ t ↔
      (jobs j).processing ≤ servedBefore
        (srpt_swap_sched jobs sched t s a b q) j t :=
    fun j => srpt_scount_attain jobs _ j t (hcompW j)
  by_cases hE : sched s = some b ∧ t ≤ q ∧ 2 ≤ remaining jobs sched a s ∧
      servedBefore sched b t = (jobs b).processing
  · have hss := hE.1
    have htq := hE.2.1
    have hrem2 : 2 ≤ remaining jobs sched a s := hE.2.2.1
    have hbt := hE.2.2.2
    have hab : a ≠ b := fun hcon => hne (by rw [hss, ha, hcon])
    have hnoa : ∀ r, s ≤ r → r < t → sched r ≠ some a := by
      intro r hsr hrt
      rcases lt_or_eq_of_le hsr with hlt | heq
      · exact hmin r (by omega) hlt
      · rw [← heq, hss]
        exact fun h => hab (Option.some_inj.mp h).symm
    have hagree : ∀ r, r < s →
        srpt_swap_sched jobs sched t s a b q r = sched r := by
      intro r hrs
      simp only [srpt_swap_sched]
      rw [ite_eq_left hE]
      have h1 : ¬ (s ≤ r ∧ r < t ∧ sched r = some b ∧
          servedBefore sched b r - servedBefore sched b s <
            remaining jobs sched a s) := by
        intro h
        have hsr := h.1
        omega
      rw [ite_eq_right h1]
      have h2 : ¬ (t ≤ r ∧ sched r = some a ∧
          servedBefore sched a r - servedBefore sched a t <
            remaining jobs sched a s) := by
        intro h
        have htr := h.1
        omega
      rw [ite_eq_right h2]
    have hpt : ∀ r, r < t →
        ((srpt_swap_sched jobs sched t s a b q r = some a) ↔
          ((r < s ∧ sched r = some a) ∨
            (s ≤ r ∧ sched r = some b ∧
              servedBefore sched b r - servedBefore sched b s <
                remaining jobs sched a s))) := by
      intro r hrt
      simp only [srpt_swap_sched]
      rw [ite_eq_left hE]
      by_cases h1 : s ≤ r ∧ r < t ∧ sched r = some b ∧
          servedBefore sched b r - servedBefore sched b s <
            remaining jobs sched a s
      · rw [ite_eq_left h1]
        constructor
        · intro _
          exact Or.inr ⟨h1.1, h1.2.2.1, h1.2.2.2⟩
        · intro _
          rfl
      · rw [ite_eq_right h1]
        by_cases h2 : t ≤ r ∧ sched r = some a ∧
            servedBefore sched a r - servedBefore sched a t <
              remaining jobs sched a s
        · obtain ⟨htr, -, -⟩ := h2
          have hcon : False := by omega
          exact False.elim hcon
        · rw [ite_eq_right h2]
          constructor
          · intro hsa
            rcases lt_or_ge r s with hrs | hsr
            · exact Or.inl ⟨hrs, hsa⟩
            · exact False.elim (hnoa r hsr hrt hsa)
          · intro hdis
            rcases hdis with ⟨hrs, hsa⟩ | ⟨hsr, hsb, hrank⟩
            · exact hsa
            · exact False.elim (h1 ⟨hsr, hrt, hsb, hrank⟩)
    have hsplit : servedBefore (srpt_swap_sched jobs sched t s a b q) a t =
        servedBefore sched a s +
          ((Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b ∧
            servedBefore sched b r - servedBefore sched b s <
              remaining jobs sched a s)).card := by
      have hsw : servedBefore (srpt_swap_sched jobs sched t s a b q) a t =
          ((Finset.range t).filter
            (fun r => srpt_swap_sched jobs sched t s a b q r = some a)).card := rfl
      have hsa : servedBefore sched a s =
          ((Finset.range s).filter (fun r => sched r = some a)).card := rfl
      rw [hsw, hsa]
      have hset : (Finset.range t).filter
            (fun r => srpt_swap_sched jobs sched t s a b q r = some a) =
          (Finset.range s).filter (fun r => sched r = some a) ∪
            (Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b ∧
              servedBefore sched b r - servedBefore sched b s <
                remaining jobs sched a s) := by
        ext r
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
        by_cases hrt : r < t
        · have hiff := hpt r hrt
          simp only [hrt, true_and]
          exact hiff
        · have hcon : r < s → False := by omega
          simp only [hrt, false_and, or_false]
          exact iff_of_false not_false (fun h => hcon h.1)
      have hdisj : Disjoint ((Finset.range s).filter (fun r => sched r = some a))
          ((Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b ∧
            servedBefore sched b r - servedBefore sched b s <
              remaining jobs sched a s)) := by
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_filter, Finset.mem_range] at hr1 hr2
        omega
      rw [hset, Finset.card_union_of_disjoint hdisj]
    have hrank := srpt_scompa_gap_rank sched s b
      (remaining jobs sched a s) t (le_of_lt hs)
    have hsplitB := srpt_scompa_gap_split sched s b t (le_of_lt hs)
    have hsb_lt : servedBefore sched b s < (jobs b).processing := by
      have h1 : servedBefore sched b s ≤
          servedBefore sched b (s + 1) :=
        srpt_comp_served_mono sched b (by omega)
      have h2 : servedBefore sched b (s + 1) =
          servedBefore sched b s + 1 :=
        srpt_svc_step_add sched b s hss
      have h3 : servedBefore sched b (s + 1) ≤
          servedBefore sched b t :=
        srpt_comp_served_mono sched b (by omega)
      omega
    have hmemB : (jobs b).release ≤ s ∧
        0 < remaining jobs (srptPrefix jobs s) b s := by
      refine ⟨hvalid s b hss, ?_⟩
      have htr := srpt_svc_served_prefix jobs b s
      have hsa := hserv b
      simp only [remaining]
      omega
    have heq : srptSchedule jobs s =
        srptChoice jobs (srptPrefix jobs s) s := by
      simp [srptSchedule, srptPrefix]
    have hch : srptChoice jobs (srptPrefix jobs s) s = some a := by
      rw [← heq, ha]
    have hmin_le : remaining jobs sched a s ≤ remaining jobs sched b s := by
      have hmin_pref := srpt_scompa_gap_choice_min jobs (srptPrefix jobs s) s
        a b hch hmemB
      have htra := srpt_svc_served_prefix jobs a s
      have htrb := srpt_svc_served_prefix jobs b s
      have hsaa := hserv a
      have hsba := hserv b
      simp only [remaining] at hmin_pref ⊢
      omega
    have hRK : remaining jobs sched a s ≤
        ((Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b)).card := by
      simp only [remaining] at hmin_le ⊢
      omega
    have hminEq : min (remaining jobs sched a s)
        (((Finset.range t).filter (fun r => s ≤ r ∧ sched r = some b)).card) =
        remaining jobs sched a s :=
      min_eq_left hRK
    have haWserv : (jobs a).processing ≤ servedBefore
        (srpt_swap_sched jobs sched t s a b q) a t := by
      rw [hsplit, hrank, hminEq]
      simp only [remaining]
      omega
    have haW : completionTime jobs
        (srpt_swap_sched jobs sched t s a b q) a ≤ t :=
      (hiffW a).mpr haWserv
    have hsplitA0 := srpt_scompa_gap_split sched s a t (le_of_lt hs)
    have hemptyA : (Finset.range t).filter
        (fun r => s ≤ r ∧ sched r = some a) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      obtain ⟨hrt, hsr, hsa⟩ := hr
      exact hnoa r hsr hrt hsa
    have hservAt : servedBefore sched a t =
        servedBefore sched a s := by
      rw [hsplitA0, hemptyA, Finset.card_empty, Nat.add_zero]
    have haS : ¬ completionTime jobs sched a ≤ t := by
      intro hle
      have hle' := (hiffS a).mp hle
      rw [hservAt] at hle'
      simp only [remaining] at hrem2
      omega
    have hbS : completionTime jobs sched b ≤ t :=
      (hiffS b).mpr (by omega)
    have hswap_s_a : srpt_swap_sched jobs sched t s a b q s = some a := by
      simp only [srpt_swap_sched]
      rw [ite_eq_left hE]
      have h1 : s ≤ s ∧ s < t ∧ sched s = some b ∧
          servedBefore sched b s - servedBefore sched b s <
            remaining jobs sched a s := by
        refine ⟨le_refl s, hs, hss, ?_⟩
        rw [Nat.sub_self]
        omega
      rw [ite_eq_left h1]
    have hab' : some a ≠ some b :=
      fun h => hab (Option.some_inj.mp h)
    have hsubB : (Finset.range t).filter
        (fun r => srpt_swap_sched jobs sched t s a b q r = some b) ⊆
        ((Finset.range t).filter (fun r => sched r = some b)).erase s := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_range,
        Finset.mem_erase] at hr ⊢
      obtain ⟨hrt, hsw⟩ := hr
      have hrs : r ≠ s := by
        intro hcon
        subst hcon
        rw [hswap_s_a] at hsw
        exact absurd hsw hab'
      have hsch : sched r = some b := by
        rcases lt_or_ge r s with hlt | hge
        · rw [hagree r hlt] at hsw
          exact hsw
        · have h1 : ¬ (s ≤ r ∧ r < t ∧ sched r = some b ∧
              servedBefore sched b r - servedBefore sched b s <
                remaining jobs sched a s) := by
            intro hcon
            have hswr : srpt_swap_sched jobs sched t s a b q r =
                some a := by
              simp only [srpt_swap_sched]
              rw [ite_eq_left hE, ite_eq_left hcon]
            rw [hswr] at hsw
            exact absurd hsw hab'
          have h2 : ¬ (t ≤ r ∧ sched r = some a ∧
              servedBefore sched a r - servedBefore sched a t <
                remaining jobs sched a s) := by
            intro hcon
            have htr := hcon.1
            omega
          simp only [srpt_swap_sched] at hsw
          rw [ite_eq_left hE, ite_eq_right h1, ite_eq_right h2] at hsw
          exact hsw
      exact ⟨hrs, hrt, hsch⟩
    have hsmem : s ∈ (Finset.range t).filter
        (fun r => sched r = some b) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hs, hss⟩
    have hbWserv : servedBefore
        (srpt_swap_sched jobs sched t s a b q) b t <
        (jobs b).processing := by
      have hle := Finset.card_le_card hsubB
      rw [Finset.card_erase_of_mem hsmem] at hle
      have hlt : ((Finset.range t).filter
          (fun r => srpt_swap_sched jobs sched t s a b q r = some b)).card <
          (jobs b).processing := by
        have hbtc : ((Finset.range t).filter
            (fun r => sched r = some b)).card = (jobs b).processing := hbt
        omega
      exact hlt
    have hbW : ¬ completionTime jobs
        (srpt_swap_sched jobs sched t s a b q) b ≤ t := by
      intro hle
      have hle' := (hiffW b).mp hle
      omega
    have hservOth : ∀ j, j ≠ a → j ≠ b → servedBefore
        (srpt_swap_sched jobs sched t s a b q) j t =
        servedBefore sched j t := by
      intro j hja hjb
      have ha' : some a ≠ some j :=
        fun h => hja (Option.some_inj.mp h).symm
      have hb'' : some b ≠ some j :=
        fun h => hjb (Option.some_inj.mp h).symm
      have hpt : ∀ r, (srpt_swap_sched jobs sched t s a b q r = some j) ↔
          (sched r = some j) := by
        intro r
        simp only [srpt_swap_sched]
        rw [ite_eq_left hE]
        by_cases h1 : s ≤ r ∧ r < t ∧ sched r = some b ∧
            servedBefore sched b r - servedBefore sched b s <
              remaining jobs sched a s
        · rw [ite_eq_left h1]
          have hbb : ¬ sched r = some j := by
            rw [h1.2.2.1]
            exact hb''
          exact iff_of_false ha' hbb
        · rw [ite_eq_right h1]
          by_cases h2 : t ≤ r ∧ sched r = some a ∧
              servedBefore sched a r - servedBefore sched a t <
                remaining jobs sched a s
          · rw [ite_eq_left h2]
            have haa : ¬ sched r = some j := by
              rw [h2.2.1]
              exact ha'
            exact iff_of_false hb'' haa
          · rw [ite_eq_right h2]
      simp only [servedBefore]
      congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_range]
      by_cases hr : r < t
      · simp [hr, hpt r]
      · simp [hr]
    have hoth : ∀ j, j ≠ a → j ≠ b →
        (completionTime jobs (srpt_swap_sched jobs sched t s a b q) j ≤ t ↔
          completionTime jobs sched j ≤ t) := by
      intro j hja hjb
      rw [hiffW j, hiffS j, hservOth j hja hjb]
    exact srpt_scount_trade jobs sched
      (srpt_swap_sched jobs sched t s a b q) t a b hab haS haW hbS hbW hoth
  · by_cases hqt : q < t
    · have heq : ∀ j, servedBefore
          (srpt_swap_sched jobs sched t s a b q) j t =
          servedBefore sched j t := by
        intro j
        have hU : srpt_swap_sched jobs sched t s a b q =
            (fun r => if r = s then sched q else if r = q then sched s
              else sched r) := by
          simp only [srpt_swap_sched]
          rw [ite_eq_right hE]
        rw [hU]
        exact srpt_scomp_swap_count sched s q j t (by omega) hs hqt
      have hfil : Finset.univ.filter
          (fun j => completionTime jobs
            (srpt_swap_sched jobs sched t s a b q) j ≤ t) =
          Finset.univ.filter
            (fun j => completionTime jobs sched j ≤ t) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rw [hiffW j, hiffS j, heq j]
      unfold srpt_opt_completedCount
      rw [hfil]
    · have htq : t ≤ q := by omega
      have hswap_eq : ∀ r, r ≠ s → r ≠ q →
          srpt_swap_sched jobs sched t s a b q r = sched r := by
        intro r hrs hrq
        simp only [srpt_swap_sched]
        rw [ite_eq_right hE, ite_eq_right hrs, ite_eq_right hrq]
      have hswap_s : srpt_swap_sched jobs sched t s a b q s = sched q := by
        simp only [srpt_swap_sched]
        rw [ite_eq_right hE, ite_eq_left rfl]
      by_cases hss0 : sched s = none
      · have hswapS_a : srpt_swap_sched jobs sched t s a b q s = some a := by
          rw [hswap_s, hqa]
        have hservEq : ∀ j, j ≠ a → servedBefore
            (srpt_swap_sched jobs sched t s a b q) j t =
            servedBefore sched j t := by
          intro j hja
          simp only [servedBefore]
          congr 1
          ext r
          simp only [Finset.mem_filter, Finset.mem_range]
          by_cases hr : r < t
          · have hrq : r ≠ q := by omega
            by_cases hrs : r = s
            · subst hrs
              have haj : some a ≠ some j :=
                fun h => hja (Option.some_inj.mp h).symm
              simp [hr, hswapS_a, hss0, haj]
            · simp [hr, hswap_eq r hrs hrq]
          · simp [hr]
        have hsubA : (Finset.range t).filter (fun r => sched r = some a) ⊆
            (Finset.range t).filter (fun r =>
              srpt_swap_sched jobs sched t s a b q r = some a) := by
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
          obtain ⟨hrt, hsa⟩ := hr
          refine ⟨hrt, ?_⟩
          by_cases hrs : r = s
          · subst hrs
            rw [hss0] at hsa
            simp at hsa
          · have hrq : r ≠ q := by omega
            rw [hswap_eq r hrs hrq]
            exact hsa
        have hsub : Finset.univ.filter
            (fun j => completionTime jobs sched j ≤ t) ⊆
            Finset.univ.filter (fun j => completionTime jobs
              (srpt_swap_sched jobs sched t s a b q) j ≤ t) := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_cases hja : j = a
          · rw [hja] at hj ⊢
            apply (hiffW a).mpr
            have hleS := (hiffS a).mp hj
            have hleA : servedBefore sched a t ≤
                servedBefore
                  (srpt_swap_sched jobs sched t s a b q) a t :=
              Finset.card_le_card hsubA
            omega
          · have heqj := hservEq j hja
            have hleS := (hiffS j).mp hj
            apply (hiffW j).mpr
            omega
        have hcard := Finset.card_le_card hsub
        unfold srpt_opt_completedCount
        exact hcard
      · obtain ⟨c, hc⟩ := Option.ne_none_iff_exists.mp hss0
        have hss : sched s = some c := hc.symm
        by_cases hcb : c = b
        · have hac_ne : a ≠ c :=
            fun hcon => hne (by rw [hss, ha, hcon])
          have hca_ne : c ≠ a :=
            fun hcon => hne (by rw [hss, ha, hcon])
          have hswapS_a : srpt_swap_sched jobs sched t s a b q s =
              some a := by
            rw [hswap_s, hqa]
          have hservEq : ∀ j, j ≠ a → j ≠ c → servedBefore
              (srpt_swap_sched jobs sched t s a b q) j t =
              servedBefore sched j t := by
            intro j hja hjc
            simp only [servedBefore]
            congr 1
            ext r
            simp only [Finset.mem_filter, Finset.mem_range]
            by_cases hr : r < t
            · have hrq : r ≠ q := by omega
              by_cases hrs : r = s
              · rw [hrs] at hr ⊢
                simp only [hr, true_and]
                have haj : some a ≠ some j :=
                  fun h => hja (Option.some_inj.mp h).symm
                have hcj : some c ≠ some j :=
                  fun h => hjc (Option.some_inj.mp h).symm
                have e1 : srpt_swap_sched jobs sched t s a b q s =
                    some a := by
                  rw [hswap_s, hqa]
                exact iff_of_false
                  (by rw [e1]; exact haj)
                  (by rw [hss]; exact hcj)
              · simp [hr, hswap_eq r hrs hrq]
            · simp [hr]
          have hsubA : (Finset.range t).filter (fun r => sched r = some a) ⊆
              (Finset.range t).filter (fun r =>
                srpt_swap_sched jobs sched t s a b q r = some a) := by
            intro r hr
            simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
            obtain ⟨hrt, hsa⟩ := hr
            refine ⟨hrt, ?_⟩
            by_cases hrs : r = s
            · subst hrs
              rw [hss] at hsa
              exact absurd (Option.some_inj.mp hsa) hca_ne
            · have hrq : r ≠ q := by omega
              rw [hswap_eq r hrs hrq]
              exact hsa
          by_cases hkeep : completionTime jobs sched c ≤ t →
              completionTime jobs
                (srpt_swap_sched jobs sched t s a b q) c ≤ t
          · have hsub : Finset.univ.filter
                (fun j => completionTime jobs sched j ≤ t) ⊆
                Finset.univ.filter (fun j => completionTime jobs
                  (srpt_swap_sched jobs sched t s a b q) j ≤ t) := by
              intro j hj
              simp only [Finset.mem_filter, Finset.mem_univ,
                true_and] at hj ⊢
              by_cases hja : j = a
              · rw [hja] at hj ⊢
                apply (hiffW a).mpr
                have hleS := (hiffS a).mp hj
                have hleA : servedBefore sched a t ≤
                    servedBefore
                      (srpt_swap_sched jobs sched t s a b q) a t :=
                  Finset.card_le_card hsubA
                omega
              · by_cases hjc : j = c
                · rw [hjc] at hj ⊢
                  exact hkeep hj
                · have heqj := hservEq j hja hjc
                  have hleS := (hiffS j).mp hj
                  apply (hiffW j).mpr
                  omega
            have hcard := Finset.card_le_card hsub
            unfold srpt_opt_completedCount
            exact hcard
          · have hdropS : completionTime jobs sched c ≤ t := by
              by_contra hcon
              exact hkeep (fun h => absurd h hcon)
            have hdropW : ¬ completionTime jobs
                (srpt_swap_sched jobs sched t s a b q) c ≤ t :=
              fun h => hkeep (fun _ => h)
            have hCset : (Finset.range t).filter
                (fun r => srpt_swap_sched jobs sched t s a b q r = some c) =
                ((Finset.range t).filter
                  (fun r => sched r = some c)).erase s := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_range,
                Finset.mem_erase]
              by_cases hrt : r < t
              · have hrq : r ≠ q := by omega
                by_cases hrs : r = s
                · subst hrs
                  have hac : some a ≠ some c :=
                    fun h => hac_ne (Option.some_inj.mp h)
                  simp [hrt, hswapS_a, hac]
                · simp [hrt, hrs, hswap_eq r hrs hrq]
              · simp [hrt]
            have hsmemC : s ∈ (Finset.range t).filter
                (fun r => sched r = some c) := by
              simp only [Finset.mem_filter, Finset.mem_range]
              exact ⟨hs, hss⟩
            have hservC : servedBefore
                (srpt_swap_sched jobs sched t s a b q) c t =
                servedBefore sched c t - 1 := by
              have hcardC : ((Finset.range t).filter
                  (fun r => srpt_swap_sched jobs sched t s a b q r =
                    some c)).card =
                  ((Finset.range t).filter
                    (fun r => sched r = some c)).card - 1 := by
                rw [hCset, Finset.card_erase_of_mem hsmemC]
              exact hcardC
            have hCexact : servedBefore sched c t =
                (jobs c).processing := by
              have hleS := (hiffS c).mp hdropS
              have hnl : ¬ (jobs c).processing ≤
                  servedBefore sched c t - 1 := by
                intro hcon
                rw [← hservC] at hcon
                exact hdropW ((hiffW c).mpr hcon)
              omega
            have hss_b : sched s = some b := by rw [hss, hcb]
            have hserv_b : servedBefore sched b t =
                (jobs b).processing := by
              rw [← hcb]
              exact hCexact
            have hrem1 : remaining jobs sched a s < 2 := by
              by_contra hcon
              have hcon' : 2 ≤ remaining jobs sched a s := by omega
              exact hE ⟨hss_b, htq, hcon', hserv_b⟩
            have heqS : srptSchedule jobs s =
                srptChoice jobs (srptPrefix jobs s) s := by
              simp [srptSchedule, srptPrefix]
            have hchS : srptChoice jobs (srptPrefix jobs s) s = some a := by
              rw [← heqS, ha]
            have hmemS :=
              srpt_svc_choice_mem jobs (srptPrefix jobs s) s a hchS
            have hsunfin : 0 < remaining jobs sched a s := by
              have h2 := hmemS.2
              have htr := srpt_svc_served_prefix jobs a s
              have hsa := hserv a
              simp only [remaining] at h2 ⊢
              omega
            have hremEq : remaining jobs sched a s = 1 := by omega
            have hservAt : servedBefore sched a t =
                servedBefore sched a s := by
              have hsetA : (Finset.range t).filter
                    (fun r => sched r = some a) =
                    (Finset.range s).filter
                      (fun r => sched r = some a) := by
                ext r
                simp only [Finset.mem_filter, Finset.mem_range]
                by_cases hrt : r < t
                · by_cases hrs : r < s
                  · simp [hrt, hrs]
                  · have hsr : s ≤ r := by omega
                    rcases lt_or_eq_of_le hsr with hlt | heq
                    · have hna := hmin r (by omega) hlt
                      simp [hrt, hrs, hna]
                    · have hna : sched s ≠ some a := by
                        rw [hss]
                        exact fun h => hca_ne (Option.some_inj.mp h)
                      rw [← heq]
                      simp [hs, lt_self_iff_false, hna]
                · have hrs : ¬ r < s := by omega
                  simp [hrt, hrs]
              have hcardA := congrArg Finset.card hsetA
              exact hcardA
            have hAset : (Finset.range t).filter
                (fun r => srpt_swap_sched jobs sched t s a b q r = some a) =
                insert s ((Finset.range t).filter
                  (fun r => sched r = some a)) := by
              ext r
              simp only [Finset.mem_filter, Finset.mem_range,
                Finset.mem_insert]
              by_cases hrt : r < t
              · have hrq : r ≠ q := by omega
                by_cases hrs : r = s
                · subst hrs
                  simp [hrt, hswapS_a]
                · simp [hrt, hrs, hswap_eq r hrs hrq]
              · have hrs : r ≠ s := by omega
                simp [hrt, hrs]
            have hsnotA : s ∉ (Finset.range t).filter
                (fun r => sched r = some a) := by
              simp only [Finset.mem_filter, Finset.mem_range]
              intro hcon
              obtain ⟨_, hsa⟩ := hcon
              rw [hss] at hsa
              exact hca_ne (Option.some_inj.mp hsa)
            have hservW : servedBefore
                (srpt_swap_sched jobs sched t s a b q) a t =
                servedBefore sched a t + 1 := by
              have hcardW : ((Finset.range t).filter
                  (fun r => srpt_swap_sched jobs sched t s a b q r =
                    some a)).card =
                  ((Finset.range t).filter
                    (fun r => sched r = some a)).card + 1 := by
                rw [hAset, Finset.card_insert_of_notMem hsnotA]
              exact hcardW
            have haS : ¬ completionTime jobs sched a ≤ t := by
              intro hle
              have hle' := (hiffS a).mp hle
              rw [hservAt] at hle'
              simp only [remaining] at hremEq
              omega
            have haW : completionTime jobs
                (srpt_swap_sched jobs sched t s a b q) a ≤ t := by
              apply (hiffW a).mpr
              rw [hservW, hservAt]
              simp only [remaining] at hremEq ⊢
              omega
            have hoth : ∀ j, j ≠ a → j ≠ c →
                (completionTime jobs
                  (srpt_swap_sched jobs sched t s a b q) j ≤ t ↔
                  completionTime jobs sched j ≤ t) := by
              intro j hja hjc
              rw [hiffW j, hiffS j, hservEq j hja hjc]
            exact srpt_scount_trade jobs sched
              (srpt_swap_sched jobs sched t s a b q) t a c hac_ne haS haW
              hdropS hdropW hoth
        · rcases hsbnd with hsb | hsb
          · exact absurd (Option.some_inj.mp (hss.symm.trans hsb)) hcb
          · rw [hsb] at hss
            cases hss

private theorem srpt_swap_gap_none {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job)
    (sched : Nat → Option J) (hvalid : ValidSchedule jobs sched)
    (hcomp : ∀ j, Completes jobs sched j) (t s : Nat) (hs : s < t)
    (hag : ∀ r, r < s → sched r = srptSchedule jobs r)
    (hne : sched s ≠ srptSchedule jobs s)
    (hserv : ∀ j, servedBefore sched j s =
      servedBefore (srptSchedule jobs) j s)
    (hSrpt : srptSchedule jobs s = none) :
    (∀ j, Completes jobs (fun r => if r = s then none else sched r) j) ∧
      srpt_opt_completedCount jobs sched t ≤
        srpt_opt_completedCount jobs
          (fun r => if r = s then none else sched r) t := by
  have hsne : sched s ≠ none := by
    rw [hSrpt] at hne
    exact hne
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists.mp hsne
  have hbsched : sched s = some b := hb.symm
  have hrelb : (jobs b).release ≤ s := hvalid s b hbsched
  have heq : srptSchedule jobs s =
      srptChoice jobs (srptPrefix jobs s) s := by
    simp [srptSchedule, srptPrefix]
  have hchoice : srptChoice jobs (srptPrefix jobs s) s = none := by
    rw [← heq, hSrpt]
  have hempty : ∀ j, ¬ ((jobs j).release ≤ s ∧
      0 < remaining jobs (srptPrefix jobs s) j s) := by
    intro j hj
    have hmem : j ∈ Finset.univ.filter (fun j =>
        (jobs j).release ≤ s ∧
          0 < remaining jobs (srptPrefix jobs s) j s) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hne' : (Finset.univ.filter (fun j =>
        (jobs j).release ≤ s ∧
          0 < remaining jobs (srptPrefix jobs s) j s)).Nonempty :=
      ⟨j, hmem⟩
    simp only [srptChoice] at hchoice
    split at hchoice
    next heq2 =>
      cases hchoice
    next heq2 =>
      exact absurd hne' heq2
  have hrem0 : remaining jobs (srptPrefix jobs s) b s = 0 := by
    by_contra hcon
    have hpos : 0 < remaining jobs (srptPrefix jobs s) b s := by omega
    exact hempty b ⟨hrelb, hpos⟩
  have htr := srpt_svc_served_prefix jobs b s
  have hsa := hserv b
  have hdone : (jobs b).processing ≤ servedBefore sched b s := by
    have h0 := hrem0
    simp only [remaining] at h0
    omega
  have hle : ∀ (j : J) (u : Nat), u ≤ s →
      servedBefore (fun r => if r = s then none else sched r) j u =
        servedBefore sched j u := by
    intro j u hus
    simp only [servedBefore]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases hx : x < u
    · have hxs : x ≠ s := by omega
      simp [hx, hxs]
    · simp [hx]
  have hne_b : ∀ (j : J), j ≠ b → ∀ (u : Nat),
      servedBefore (fun r => if r = s then none else sched r) j u =
        servedBefore sched j u := by
    intro j hjb u
    simp only [servedBefore]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases hx : x < u
    · by_cases hxs : x = s
      · subst hxs
        have hbj : b ≠ j := fun h => hjb h.symm
        simp [hx, hbsched, hbj]
      · simp [hx, hxs]
    · simp [hx]
  have hcomp' : ∀ j,
      Completes jobs (fun r => if r = s then none else sched r) j := by
    intro j
    by_cases hjb : j = b
    · subst hjb
      have hls := hle j s (le_refl s)
      simp only [Completes]
      exact ⟨s, by rw [hls]; exact hdone⟩
    · obtain ⟨T, hT⟩ := hcomp j
      have heqT := hne_b j hjb T
      simp only [Completes]
      exact ⟨T, by rw [heqT]; exact hT⟩
  have hattS : ∀ j, (jobs j).processing ≤
      servedBefore sched j (completionTime jobs sched j) := by
    intro j
    have hc := hcomp j
    simp only [Completes] at hc
    simp only [completionTime, dite_eq_left hc]
    exact Nat.find_spec hc
  have hmin' : ∀ j u, (jobs j).processing ≤
      servedBefore (fun r => if r = s then none else sched r) j u →
      completionTime jobs (fun r => if r = s then none else sched r) j ≤ u := by
    intro j u hu
    have hc := hcomp' j
    simp only [Completes] at hc
    simp only [completionTime, dite_eq_left hc]
    exact Nat.find_min' hc hu
  have hle_ct : ∀ j, completionTime jobs sched j ≤ t →
      completionTime jobs (fun r => if r = s then none else sched r) j ≤ t := by
    intro j hj
    by_cases hjb : j = b
    · subst hjb
      have hwit : (jobs j).processing ≤
          servedBefore (fun r => if r = s then none else sched r) j s := by
        rw [hle j s (le_refl s)]
        exact hdone
      have hmin := hmin' j s hwit
      omega
    · have hatt := hattS j
      have heqC := hne_b j hjb (completionTime jobs sched j)
      have hatt' : (jobs j).processing ≤ servedBefore
          (fun r => if r = s then none else sched r) j
          (completionTime jobs sched j) := by
        rw [heqC]
        exact hatt
      have hmin := hmin' j (completionTime jobs sched j) hatt'
      omega
  have hsub : Finset.univ.filter
      (fun j => completionTime jobs sched j ≤ t) ⊆
      Finset.univ.filter (fun j => completionTime jobs
        (fun r => if r = s then none else sched r) j ≤ t) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hle_ct j hj
  have hcard := Finset.card_le_card hsub
  refine ⟨hcomp', ?_⟩
  unfold srpt_opt_completedCount
  exact hcard

private theorem srpt_cnt_gap_swap {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) (sched : Nat → Option J)
    (hvalid : ValidSchedule jobs sched)
    (hcomp : ∀ j, Completes jobs sched j) (t s : Nat) (hs : s < t)
    (hag : ∀ r, r < s → sched r = srptSchedule jobs r)
    (hne : sched s ≠ srptSchedule jobs s)
    (hserv : ∀ j, servedBefore sched j s =
      servedBefore (srptSchedule jobs) j s) :
    ∃ sched' : Nat → Option J, ValidSchedule jobs sched' ∧
      (∀ j, Completes jobs sched' j) ∧
      (∀ r, r < s + 1 → sched' r = srptSchedule jobs r) ∧
      srpt_opt_completedCount jobs sched t ≤
        srpt_opt_completedCount jobs sched' t := by
  by_cases hSrpt : srptSchedule jobs s = none
  · have hgap := srpt_swap_gap_none jobs sched hvalid hcomp t s hs hag
      hne hserv hSrpt
    refine ⟨fun r => if r = s then none else sched r, ?_, hgap.1, ?_, hgap.2⟩
    · intro u j hu
      by_cases hus : u = s
      · subst hus
        simp at hu
      · simp only [ite_eq_right hus] at hu
        exact hvalid u j hu
    · intro r hr
      by_cases hrs : r = s
      · subst hrs
        simp [hSrpt]
      · have hrs' : r < s := by omega
        simp [hrs, hag r hrs']
  · obtain ⟨a, ha⟩ := Option.ne_none_iff_exists.mp hSrpt
    have hsnot : sched s ≠ some a := by
      rw [← ha] at hne
      exact hne
    have heq : srptSchedule jobs s =
        srptChoice jobs (srptPrefix jobs s) s := by
      simp [srptSchedule, srptPrefix]
    have hmem : (jobs a).release ≤ s ∧
        0 < remaining jobs (srptPrefix jobs s) a s :=
      srpt_svc_choice_mem jobs (srptPrefix jobs s) s a
        (by rw [← heq]; exact ha.symm)
    have hsunfin : 0 < remaining jobs sched a s := by
      have h2 := hmem.2
      have htr := srpt_svc_served_prefix jobs a s
      have hsa := hserv a
      simp only [remaining] at h2 ⊢
      omega
    have hlt : servedBefore sched a s < (jobs a).processing := by
      have h2 := hsunfin
      simp only [remaining] at h2
      omega
    obtain ⟨T, hT⟩ := hcomp a
    have hsT : s ≤ T := by
      by_contra hcon
      have hltT : T < s := not_le.mp hcon
      have hm := srpt_comp_served_mono sched a (le_of_lt hltT)
      omega
    have hcard : servedBefore sched a s <
        servedBefore sched a T := by omega
    have hsub : (Finset.range s).filter (fun r => sched r = some a) ⊆
        (Finset.range T).filter (fun r => sched r = some a) :=
      Finset.filter_subset_filter _
        ((Finset.range_subset_range).mpr hsT)
    have hcard' : ((Finset.range s).filter
          (fun r => sched r = some a)).card <
          ((Finset.range T).filter
            (fun r => sched r = some a)).card := hcard
    have hexmem : ∃ x, x ∈ (Finset.range T).filter
        (fun r => sched r = some a) ∧
        x ∉ (Finset.range s).filter (fun r => sched r = some a) := by
      by_contra hcon
      have hsub2 : (Finset.range T).filter (fun r => sched r = some a) ⊆
          (Finset.range s).filter (fun r => sched r = some a) := by
        intro x hx
        by_contra hnx
        exact hcon ⟨x, hx, hnx⟩
      have heqAB : (Finset.range T).filter (fun r => sched r = some a) =
          (Finset.range s).filter (fun r => sched r = some a) :=
        Finset.Subset.antisymm hsub2 hsub
      rw [heqAB] at hcard'
      exact lt_irrefl _ hcard'
    obtain ⟨r, hrmem, hrnmem⟩ := hexmem
    simp only [Finset.mem_filter, Finset.mem_range] at hrmem hrnmem
    have hrs : s < r := by
      by_contra hcon
      have hle : r ≤ s := not_lt.mp hcon
      rcases lt_or_eq_of_le hle with hlt' | heq3
      · exact hrnmem ⟨hlt', hrmem.2⟩
      · subst heq3
        exact hsnot hrmem.2
    have hex' : ∃ q, s < q ∧ sched q = some a := ⟨r, hrs, hrmem.2⟩
    have hqspec := Nat.find_spec hex'
    have hq1 : s < Nat.find hex' := hqspec.1
    have hq2 : sched (Nat.find hex') = some a := hqspec.2
    have hq3 : ∀ u, u < Nat.find hex' → s < u → sched u ≠ some a := by
      intro u hu1 hu2 hu3
      have hle := Nat.find_min' hex' ⟨hu2, hu3⟩
      omega
    by_cases hsched : sched s = none
    · refine ⟨srpt_swap_sched jobs sched t s a a (Nat.find hex'),
        ?_, ?_, ?_, ?_⟩
      · exact srpt_swap_valid jobs sched hvalid t s hs a a (Nat.find hex')
          hq1 hq2 hmem.1 hmem.1
      · exact srpt_swap_gap_completes jobs sched hvalid hcomp t s hs hag
          hne hserv a a (Nat.find hex') ha.symm hq2 hq1 hq3
      · intro u hu
        simp only [srpt_swap_sched]
        have hE : ¬ (sched s = some a ∧ t ≤ Nat.find hex' ∧
            2 ≤ remaining jobs sched a s ∧
            servedBefore sched a t = (jobs a).processing) := by
          intro hcon
          simp [hsched] at hcon
        rw [ite_eq_right hE]
        by_cases hus : u = s
        · subst hus
          rw [ite_eq_left rfl, hq2]
          exact ha
        · rw [ite_eq_right hus]
          have huq : u ≠ Nat.find hex' := by omega
          rw [ite_eq_right huq]
          have hus' : u < s := by omega
          exact hag u hus'
      · exact srpt_swap_gap_count jobs sched hvalid hcomp t s hs hag hne
          hserv a a (Nat.find hex') ha.symm hq2 hq1 hq3 (Or.inr hsched)
    · obtain ⟨b', hb'⟩ := Option.ne_none_iff_exists.mp hsched
      refine ⟨srpt_swap_sched jobs sched t s a b' (Nat.find hex'),
        ?_, ?_, ?_, ?_⟩
      · exact srpt_swap_valid jobs sched hvalid t s hs a b' (Nat.find hex')
          hq1 hq2 hmem.1 (hvalid s b' hb'.symm)
      · exact srpt_swap_gap_completes jobs sched hvalid hcomp t s hs hag
          hne hserv a b' (Nat.find hex') ha.symm hq2 hq1 hq3
      · exact srpt_swap_agree jobs sched t s hs a b' (Nat.find hex') ha.symm hb'.symm
          hq2 hq1 hsunfin hag
      · exact srpt_swap_gap_count jobs sched hvalid hcomp t s hs hag hne
          hserv a b' (Nat.find hex') ha.symm hq2 hq1 hq3 (Or.inl hb'.symm)

private theorem srpt_iter_gap_agree_count {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job)
    (sched' : Nat → Option J) (hcomp : ∀ j, Completes jobs sched' j) (t : Nat)
    (hag : ∀ r, r < t → sched' r = srptSchedule jobs r) :
    srpt_opt_completedCount jobs sched' t =
      srpt_opt_completedCount jobs (srptSchedule jobs) t := by
  have hserv : ∀ j u, u ≤ t → servedBefore sched' j u =
      servedBefore (srptSchedule jobs) j u := by
    intro j u hut
    have h : ∀ s, s < u → sched' s = srptSchedule jobs s := by
      intro s hsu
      exact hag s (by omega)
    exact (srpt_cnt_gap_agree jobs sched' (srptSchedule jobs) j u h).1
  have hatt1 : ∀ j, (jobs j).processing ≤
      servedBefore sched' j (completionTime jobs sched' j) := by
    intro j
    have hc := hcomp j
    simp only [Completes] at hc
    simp only [completionTime, dite_eq_left hc]
    exact Nat.find_spec hc
  have hatt2 : ∀ j, (jobs j).processing ≤
      servedBefore (srptSchedule jobs) j
        (completionTime jobs (srptSchedule jobs) j) := by
    intro j
    have hc := srpt_gap_completes jobs j
    simp only [Completes] at hc
    simp only [completionTime, dite_eq_left hc]
    exact Nat.find_spec hc
  have hmin1 : ∀ j u, (jobs j).processing ≤ servedBefore sched' j u →
      completionTime jobs sched' j ≤ u := by
    intro j u hu
    have hc := hcomp j
    simp only [Completes] at hc
    simp only [completionTime, dite_eq_left hc]
    exact Nat.find_min' hc hu
  have hmin2 : ∀ j u, (jobs j).processing ≤
      servedBefore (srptSchedule jobs) j u →
      completionTime jobs (srptSchedule jobs) j ≤ u := by
    intro j u hu
    have hc := srpt_gap_completes jobs j
    simp only [Completes] at hc
    simp only [completionTime, dite_eq_left hc]
    exact Nat.find_min' hc hu
  have hiff : ∀ j, completionTime jobs sched' j ≤ t ↔
      completionTime jobs (srptSchedule jobs) j ≤ t := by
    intro j
    constructor
    · intro hle
      have h1 := hatt1 j
      rw [hserv j _ hle] at h1
      exact le_trans (hmin2 j _ h1) hle
    · intro hle
      have h2 := hatt2 j
      rw [← hserv j _ hle] at h2
      exact le_trans (hmin1 j _ h2) hle
  have hfil : Finset.univ.filter
      (fun j => completionTime jobs sched' j ≤ t) =
      Finset.univ.filter
        (fun j => completionTime jobs (srptSchedule jobs) j ≤ t) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hiff j
  unfold srpt_opt_completedCount
  rw [hfil]

private theorem srpt_iter_gap_le {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) (t : Nat)
    (step : ∀ (sched' : Nat → Option J),
      ValidSchedule jobs sched' → (∀ j, Completes jobs sched' j) →
      ∀ s : Nat, s < t →
      (∀ r, r < s → sched' r = srptSchedule jobs r) →
      sched' s ≠ srptSchedule jobs s →
      ∃ sched'' : Nat → Option J, ValidSchedule jobs sched'' ∧
        (∀ j, Completes jobs sched'' j) ∧
        (∀ r, r < s + 1 → sched'' r = srptSchedule jobs r) ∧
        srpt_opt_completedCount jobs sched' t ≤
          srpt_opt_completedCount jobs sched'' t) (d : Nat) :
    ∀ (sched' : Nat → Option J),
      ValidSchedule jobs sched' → (∀ j, Completes jobs sched' j) →
      ∀ s : Nat, s ≤ t → t - s ≤ d →
      (∀ r, r < s → sched' r = srptSchedule jobs r) →
      srpt_opt_completedCount jobs sched' t ≤
        srpt_opt_completedCount jobs (srptSchedule jobs) t := by
  induction d with
  | zero =>
      intro sched' hv hc s hst hds hag
      have hseq : s = t := by omega
      rw [hseq] at hag
      have heq := srpt_iter_gap_agree_count jobs sched' hc t hag
      exact Nat.le_of_eq heq
  | succ d ih =>
      intro sched' hv hc s hst hds hag
      by_cases hs : s < t
      · by_cases heq : sched' s = srptSchedule jobs s
        · have hag' : ∀ r, r < s + 1 → sched' r = srptSchedule jobs r := by
            intro r hr
            by_cases h : r < s
            · exact hag r h
            · have hrs : r = s := by omega
              rw [hrs]
              exact heq
          have hle1 : s + 1 ≤ t := by omega
          have hds' : t - (s + 1) ≤ d := by omega
          exact ih sched' hv hc (s + 1) hle1 hds' hag'
        · obtain ⟨sched'', hv'', hc'', hag'', hle⟩ :=
            step sched' hv hc s hs hag heq
          have hle1 : s + 1 ≤ t := by omega
          have hds' : t - (s + 1) ≤ d := by omega
          have hrec := ih sched'' hv'' hc'' (s + 1) hle1 hds' hag''
          exact le_trans hle hrec
      · have hseq : s = t := by omega
        rw [hseq] at hag
        have heq := srpt_iter_gap_agree_count jobs sched' hc t hag
        exact Nat.le_of_eq heq

private theorem srpt_cnt_gap_iterate {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) (sched : Nat → Option J)
    (hvalid : ValidSchedule jobs sched)
    (hcomp : ∀ j, Completes jobs sched j) (t : Nat)
    (step : ∀ (sched' : Nat → Option J),
      ValidSchedule jobs sched' → (∀ j, Completes jobs sched' j) →
      ∀ s : Nat, s < t →
      (∀ r, r < s → sched' r = srptSchedule jobs r) →
      sched' s ≠ srptSchedule jobs s →
      ∃ sched'' : Nat → Option J, ValidSchedule jobs sched'' ∧
        (∀ j, Completes jobs sched'' j) ∧
        (∀ r, r < s + 1 → sched'' r = srptSchedule jobs r) ∧
        srpt_opt_completedCount jobs sched' t ≤
          srpt_opt_completedCount jobs sched'' t) :
    srpt_opt_completedCount jobs sched t ≤
      srpt_opt_completedCount jobs (srptSchedule jobs) t := by
  have hag0 : ∀ r, r < 0 → sched r = srptSchedule jobs r :=
    fun r hr => absurd hr (by omega)
  exact srpt_iter_gap_le jobs t step (t - 0) sched hvalid hcomp 0
    (by omega) (by omega) hag0

private theorem srpt_opt_gap_count {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) (sched : Nat → Option J)
    (hvalid : ValidSchedule jobs sched) (hcomp : ∀ j, Completes jobs sched j)
    (t : Nat) :
    srpt_opt_completedCount jobs sched t ≤
      srpt_opt_completedCount jobs (srptSchedule jobs) t := by
  refine srpt_cnt_gap_iterate jobs sched hvalid hcomp t ?_
  intro sched' hv hc s hs hag hne
  have hserv : ∀ j, servedBefore sched' j s =
      servedBefore (srptSchedule jobs) j s :=
    fun j => (srpt_cnt_gap_agree jobs sched' (srptSchedule jobs) j s hag).1
  exact srpt_cnt_gap_swap jobs sched' hv hc t s hs hag hne hserv

private theorem srpt_fsum_attain {J : Type u} [DecidableEq J]
    (jobs : J → Job) (sched : Nat → Option J) (j : J)
    (h : Completes jobs sched j) :
    (jobs j).processing ≤
      servedBefore sched j (completionTime jobs sched j) := by
  simp only [Completes] at h
  simp only [completionTime, dite_eq_left h]
  exact Nat.find_spec h

private theorem srpt_fsum_release_le {J : Type u} [DecidableEq J]
    (jobs : J → Job) (sched : Nat → Option J) (j : J)
    (hvalid : ValidSchedule jobs sched)
    (hcomp : Completes jobs sched j) :
    (jobs j).release ≤ completionTime jobs sched j := by
  have hatt := srpt_fsum_attain jobs sched j hcomp
  have hpos := (jobs j).pos
  simp only [servedBefore] at hatt
  have hcard : 0 < ((Finset.range
      (completionTime jobs sched j)).filter
      (fun s => sched s = some j)).card := by
    omega
  rw [Finset.card_pos] at hcard
  obtain ⟨s, hs⟩ := hcard
  simp only [Finset.mem_filter, Finset.mem_range] at hs
  obtain ⟨hs_lt, hs_eq⟩ := hs
  have hrel := hvalid s j hs_eq
  omega

private theorem srpt_flow_gap_flow_of_sum {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job)
    (s1 s2 : Nat → Option J)
    (hv1 : ValidSchedule jobs s1) (hc1 : ∀ j, Completes jobs s1 j)
    (hv2 : ValidSchedule jobs s2) (hc2 : ∀ j, Completes jobs s2 j)
    (hsum : Finset.sum Finset.univ (fun j =>
      completionTime jobs s1 j) ≤ Finset.sum Finset.univ
      (fun j => completionTime jobs s2 j)) :
    totalFlowTime jobs s1 ≤ totalFlowTime jobs s2 := by
  have hle1 : ∀ j ∈ Finset.univ, (jobs j).release ≤
      completionTime jobs s1 j :=
    fun j _ => srpt_fsum_release_le jobs s1 j hv1 (hc1 j)
  have hle2 : ∀ j ∈ Finset.univ, (jobs j).release ≤
      completionTime jobs s2 j :=
    fun j _ => srpt_fsum_release_le jobs s2 j hv2 (hc2 j)
  have hid1 : (Finset.sum Finset.univ
        (fun j => completionTime jobs s1 j - (jobs j).release)) +
      Finset.sum Finset.univ (fun j => (jobs j).release) =
      Finset.sum Finset.univ (fun j => completionTime jobs s1 j) := by
    have hdist : Finset.sum Finset.univ
          (fun j => completionTime jobs s1 j - (jobs j).release) =
          Finset.sum Finset.univ (fun j => completionTime jobs s1 j) -
            Finset.sum Finset.univ (fun j => (jobs j).release) :=
      Finset.sum_tsub_distrib Finset.univ hle1
    have hle : Finset.sum Finset.univ (fun j => (jobs j).release) ≤
        Finset.sum Finset.univ (fun j => completionTime jobs s1 j) :=
      Finset.sum_le_sum hle1
    omega
  have hid2 : (Finset.sum Finset.univ
        (fun j => completionTime jobs s2 j - (jobs j).release)) +
      Finset.sum Finset.univ (fun j => (jobs j).release) =
      Finset.sum Finset.univ (fun j => completionTime jobs s2 j) := by
    have hdist : Finset.sum Finset.univ
          (fun j => completionTime jobs s2 j - (jobs j).release) =
          Finset.sum Finset.univ (fun j => completionTime jobs s2 j) -
            Finset.sum Finset.univ (fun j => (jobs j).release) :=
      Finset.sum_tsub_distrib Finset.univ hle2
    have hle : Finset.sum Finset.univ (fun j => (jobs j).release) ≤
        Finset.sum Finset.univ (fun j => completionTime jobs s2 j) :=
      Finset.sum_le_sum hle2
    omega
  simp only [totalFlowTime]
  omega

private theorem srpt_trunc_gap_step {J : Type u}
    (C : J → Nat) (T : Nat) (s : Finset J) :
    ∑ x ∈ s, min (C x) (T + 1) =
      (∑ x ∈ s, min (C x) T) + (s.filter (fun j => T < C j)).card := by
  classical
  have hpt : ∀ c : Nat,
      min c (T + 1) = min c T + (if T < c then 1 else 0) := by
    intro c
    by_cases h : T < c
    · rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h]
      omega
  induction s using Finset.induction with
  | empty =>
      simp [Finset.sum_empty, Finset.filter_empty, Finset.card_empty]
  | insert a s' hnot ih =>
      have e1 : ∑ x ∈ insert a s', min (C x) (T + 1) =
          min (C a) (T + 1) + ∑ x ∈ s', min (C x) (T + 1) :=
        Finset.sum_insert hnot
      have e2 : ∑ x ∈ insert a s', min (C x) T =
          min (C a) T + ∑ x ∈ s', min (C x) T :=
        Finset.sum_insert hnot
      rw [e1, e2, Finset.filter_insert]
      by_cases h : T < C a
      · rw [ite_eq_left h]
        have hnot' : a ∉ s'.filter (fun j => T < C j) :=
          fun hmem => hnot (Finset.mem_filter.mp hmem).1
        have ec := Finset.card_insert_of_notMem hnot'
        have e := hpt (C a)
        rw [ite_eq_left h] at e
        omega
      · rw [ite_eq_right h]
        have e := hpt (C a)
        rw [ite_eq_right h] at e
        omega

private theorem srpt_soc_gap_trunc {J : Type u} [Fintype J]
    (C : J → Nat) (T : Nat) :
    Finset.sum Finset.univ (fun j => min (C j) T) =
      Finset.sum (Finset.range T)
        (fun t => (Finset.univ.filter (fun j => t < C j)).card) := by
  classical
  induction T with
  | zero =>
      have h0 : ∀ j : J, min (C j) 0 = 0 := fun j => by omega
      have hL : Finset.sum Finset.univ (fun j => min (C j) 0) = 0 :=
        Finset.sum_eq_zero (fun j _ => h0 j)
      have hR : Finset.sum (Finset.range 0)
          (fun t => (Finset.univ.filter (fun j => t < C j)).card) = 0 := by
        simp [Finset.range_zero, Finset.sum_empty]
      rw [hL, hR]
  | succ T ih =>
      have hmem : T ∉ Finset.range T := Finset.notMem_range_self
      have hL := srpt_trunc_gap_step C T Finset.univ
      have hR : ∑ x ∈ insert T (Finset.range T),
          (Finset.univ.filter (fun j => x < C j)).card =
          (Finset.univ.filter (fun j => T < C j)).card +
            ∑ x ∈ Finset.range T,
              (Finset.univ.filter (fun j => x < C j)).card :=
        Finset.sum_insert hmem
      simp only [Finset.range_add_one]
      rw [hR, hL, ih]
      exact Nat.add_comm _ _

private theorem srpt_soc_compl {J : Type u} [Fintype J]
    (C : J → Nat) (t : Nat) :
    (Finset.univ.filter (fun j => t < C j)).card =
      (Finset.univ : Finset J).card -
        (Finset.univ.filter (fun j => C j ≤ t)).card := by
  have hadd := Finset.card_filter_add_card_filter_not
    (s := Finset.univ) (p := fun j => C j ≤ t)
  have hadd' : (Finset.univ.filter (fun j => C j ≤ t)).card +
      (Finset.univ.filter (fun j => ¬ C j ≤ t)).card =
      (Finset.univ : Finset J).card := hadd
  have hcongr : Finset.univ.filter (fun j => t < C j) =
      Finset.univ.filter (fun j => ¬ C j ≤ t) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt hle
      omega
    · intro h
      omega
  rw [hcongr]
  omega

private theorem srpt_flow_gap_sum_of_count {J : Type u} [Fintype J]
    [LinearOrder J] [DecidableEq J] (jobs : J → Job)
    (sched : Nat → Option J)
    (hcount : ∀ t, srpt_opt_completedCount jobs sched t ≤
      srpt_opt_completedCount jobs (srptSchedule jobs) t) :
    Finset.sum Finset.univ (fun j =>
      completionTime jobs (srptSchedule jobs) j) ≤
      Finset.sum Finset.univ
        (fun j => completionTime jobs sched j) := by
  set S1 := Finset.univ.sup
    (fun j => completionTime jobs (srptSchedule jobs) j)
  set S2 := Finset.univ.sup (fun j => completionTime jobs sched j)
  set T := S1 + S2 with hTdef
  have hle1 : ∀ j : J, completionTime jobs (srptSchedule jobs) j ≤ T := by
    intro j
    have hsup : completionTime jobs (srptSchedule jobs) j ≤ S1 :=
      Finset.le_sup (f := fun j => completionTime jobs (srptSchedule jobs) j)
        (Finset.mem_univ j)
    have hS1T : S1 ≤ T := by
      rw [hTdef]
      omega
    exact le_trans hsup hS1T
  have hle2 : ∀ j : J, completionTime jobs sched j ≤ T := by
    intro j
    have hsup : completionTime jobs sched j ≤ S2 :=
      Finset.le_sup (f := fun j => completionTime jobs sched j)
        (Finset.mem_univ j)
    have hS2T : S2 ≤ T := by
      rw [hTdef]
      omega
    exact le_trans hsup hS2T
  have hmin1 : ∀ j : J, min (completionTime jobs (srptSchedule jobs) j) T =
      completionTime jobs (srptSchedule jobs) j := by
    intro j
    have hle := hle1 j
    omega
  have hmin2 : ∀ j : J, min (completionTime jobs sched j) T =
      completionTime jobs sched j := by
    intro j
    have hle := hle2 j
    omega
  have g1 := srpt_soc_gap_trunc (J := J)
    (fun j => completionTime jobs (srptSchedule jobs) j) T
  have g2 := srpt_soc_gap_trunc (J := J)
    (fun j => completionTime jobs sched j) T
  simp only [hmin1] at g1
  simp only [hmin2] at g2
  have hcompl1 : ∀ t : Nat,
      (Finset.univ.filter
        (fun j => t < completionTime jobs (srptSchedule jobs) j)).card =
        (Finset.univ : Finset J).card -
          srpt_opt_completedCount jobs (srptSchedule jobs) t := by
    intro t
    have hc := srpt_soc_compl (J := J)
      (fun j => completionTime jobs (srptSchedule jobs) j) t
    unfold srpt_opt_completedCount
    exact hc
  have hcompl2 : ∀ t : Nat,
      (Finset.univ.filter
        (fun j => t < completionTime jobs sched j)).card =
        (Finset.univ : Finset J).card -
          srpt_opt_completedCount jobs sched t := by
    intro t
    have hc := srpt_soc_compl (J := J)
      (fun j => completionTime jobs sched j) t
    unfold srpt_opt_completedCount
    exact hc
  have hterm : ∀ t ∈ Finset.range T,
      (Finset.univ.filter
        (fun j => t < completionTime jobs (srptSchedule jobs) j)).card ≤
        (Finset.univ.filter
          (fun j => t < completionTime jobs sched j)).card := by
    intro t _
    rw [hcompl1 t, hcompl2 t]
    have hct := hcount t
    omega
  have hmono : Finset.sum (Finset.range T)
      (fun t => (Finset.univ.filter
        (fun j => t < completionTime jobs (srptSchedule jobs) j)).card) ≤
      Finset.sum (Finset.range T)
      (fun t => (Finset.univ.filter
        (fun j => t < completionTime jobs sched j)).card) :=
    Finset.sum_le_sum hterm
  rw [g1, g2]
  exact hmono

private theorem srpt_opt_gap_flow {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) (sched : Nat → Option J)
    (hvalid : ValidSchedule jobs sched) (hcomp : ∀ j, Completes jobs sched j)
    (hcount : ∀ t, srpt_opt_completedCount jobs sched t ≤
      srpt_opt_completedCount jobs (srptSchedule jobs) t) :
    totalFlowTime jobs (srptSchedule jobs) ≤ totalFlowTime jobs sched := by
  have hsum := srpt_flow_gap_sum_of_count jobs sched hcount
  exact srpt_flow_gap_flow_of_sum jobs (srptSchedule jobs) sched
    (srpt_valid jobs) (srpt_gap_completes jobs) hvalid hcomp hsum

private theorem srpt_gap_optimal {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) :
    ∀ sched, ValidSchedule jobs sched → (∀ j, Completes jobs sched j) →
      totalFlowTime jobs (srptSchedule jobs) ≤ totalFlowTime jobs sched := by
  intro sched hvalid hcomp
  exact srpt_opt_gap_flow jobs sched hvalid hcomp
    (fun t => srpt_opt_gap_count jobs sched hvalid hcomp t)

/-- Unit-slot (discrete-time) SRPT is optimal over a finite linearly ordered
job family with natural release times and strictly positive natural processing
times, using the least-job tie rule, compared against all schedules
`Nat → Option J`: the SRPT schedule is valid and completes every job, and its
total flow time is least among all valid schedules that complete every job.
This is the discrete specialization of the classical `1 | pmtn, r_j | ∑ C_j`
result (Schrage 1968) to integral data and unit slots; schedules switching at
non-integer times are outside its scope. -/
theorem srpt_optimal {J : Type u} [Fintype J] [LinearOrder J] [DecidableEq J]
    (jobs : J → Job) :
    ValidSchedule jobs (srptSchedule jobs) ∧
      (∀ j, Completes jobs (srptSchedule jobs) j) ∧
      ∀ sched, ValidSchedule jobs sched → (∀ j, Completes jobs sched j) →
        totalFlowTime jobs (srptSchedule jobs) ≤ totalFlowTime jobs sched := by
  exact ⟨srpt_valid jobs, srpt_gap_completes jobs, srpt_gap_optimal jobs⟩

/-- Service received before a time grows monotonically with that time. -/
theorem servedBefore_mono {J : Type u} [DecidableEq J]
    (sched : Nat → Option J) (j : J) {a b : Nat}
    (h : a ≤ b) :
    servedBefore sched j a ≤ servedBefore sched j b := by
  exact srpt_comp_served_mono sched j h

/-- A completing job finishes by `t` exactly when its service covers processing. -/
theorem completionTime_le_iff {J : Type u} [DecidableEq J]
    (jobs : J → Job) (sch : Nat → Option J) (j : J) (t : Nat)
    (h : Completes jobs sch j) :
    completionTime jobs sch j ≤ t ↔
      (jobs j).processing ≤ servedBefore sch j t := by
  exact srpt_scount_attain jobs sch j t h

/-- On valid schedules, a completing job finishes no earlier than its release. -/
theorem release_le_completionTime {J : Type u} [DecidableEq J]
    (jobs : J → Job) (sched : Nat → Option J) (j : J)
    (hvalid : ValidSchedule jobs sched)
    (hcomp : Completes jobs sched j) :
    (jobs j).release ≤ completionTime jobs sched j := by
  exact srpt_fsum_release_le jobs sched j hvalid hcomp

/-- If the SRPT choice at slot `t` is `k`, then `k` is released by `t` and
unfinished, and no job released by `t` and unfinished before `t` has less
remaining time than `k`. -/
theorem srptChoice_spec {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) (pref : Nat → Option J) (t : Nat)
    (k : J) (h : srptChoice jobs pref t = some k) :
    (jobs k).release ≤ t ∧ 0 < remaining jobs pref k t ∧
      ∀ c, (jobs c).release ≤ t → 0 < remaining jobs pref c t →
        remaining jobs pref k t ≤ remaining jobs pref c t := by
  obtain ⟨hr, hp⟩ := srpt_svc_choice_mem jobs pref t k h
  exact ⟨hr, hp, fun c hc1 hc2 =>
    srpt_scompa_gap_choice_min jobs pref t k c h ⟨hc1, hc2⟩⟩

/-- The SRPT schedule only runs already released jobs. -/
theorem srptSchedule_valid {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) :
    ValidSchedule jobs (srptSchedule jobs) := by
  exact srpt_valid jobs

/-- Every job completes under the SRPT schedule. -/
theorem srptSchedule_completes {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) :
    ∀ j, Completes jobs (srptSchedule jobs) j := by
  exact srpt_gap_completes jobs

/-- The SRPT schedule has least total flow time among valid completing schedules. -/
theorem totalFlowTime_srptSchedule_le {J : Type u} [Fintype J] [LinearOrder J]
    [DecidableEq J] (jobs : J → Job) :
    ∀ sched, ValidSchedule jobs sched → (∀ j, Completes jobs sched j) →
      totalFlowTime jobs (srptSchedule jobs) ≤ totalFlowTime jobs sched := by
  exact srpt_gap_optimal jobs

end Cslib.Scheduling.SingleMachine.Preemptive
