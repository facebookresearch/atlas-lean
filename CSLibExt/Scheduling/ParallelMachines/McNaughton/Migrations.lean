/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.ParallelMachines.McNaughton.Wrap
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# At most one split per internal strip boundary

A job with two positive pieces strictly straddles a boundary. Distinct jobs cannot both
strictly straddle the same boundary, since their intervals on the long strip do not
overlap. Exact boundary hits do not count as preemptions.
-/

public section

namespace Cslib.Scheduling.McNaughton

open Finset StripIntervals
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n m : ℕ}

/-- **Processors actually used by a job in the wrapped output.** Count only positive
intersections, excluding a job that ends exactly at the next row's start.

Source: migrating tasks in M. Thammawichai and E. C. Kerrigan, *Feedback Scheduling for
Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*, arXiv:1606.02635v1 (2016),
[Algorithm 1 and Fig. 1](https://arxiv.org/pdf/1606.02635v1#page=4). -/
@[expose] def machines (p : Fin n → K) (m : ℕ) (T : K) (i : Fin n) :=
  univ.filter fun j : Fin m => (portion p T i j).start < (portion p T i j).stop

omit [IsStrictOrderedRing K] in
/-- **Positive pieces and used machines correspond one to one.** Each used machine
supplies a single timed piece to this job, not a list of independently counted fragments.

Source: proved here for McNaughton's wrap construction in M. Thammawichai and E. C. Kerrigan,
*Feedback Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [Algorithm 1](https://arxiv.org/pdf/1606.02635v1#page=3). Reference:
R. McNaughton, *Scheduling with Deadlines and Loss Functions*, Management Science 6(1) (1959),
1–12, doi:10.1287/mnsc.6.1.1 (not read; unverified). -/
theorem job_pieces (p : Fin n → K) (m : ℕ) (T : K) (i : Fin n) :
    (wrap p m T).filter (fun s => s.job = i) = (machines p m T i).image (portion p T i) := by
  ext s; simp only [wrap,machines,mem_filter,mem_image,mem_univ,true_and,Prod.exists]
  constructor
  · rintro ⟨⟨⟨q,j,rfl⟩,pos⟩,rfl⟩; exact ⟨j,pos,rfl⟩
  · rintro ⟨j,pos,rfl⟩; exact ⟨⟨⟨i,j,rfl⟩,pos⟩,rfl⟩

private theorem live_bounds {p : Fin n → K} {T : K} (h : 0 ≤ T) {i : Fin n} {j : Fin m}
    (mem : j ∈ machines p m T i) :
    offset p i < (j.val+1 : K)*T ∧ (j.val : K) * T < offset p i + p i := by
  have pos := (mem_filter.mp mem).2
  change clip T (offset p i) j.val < clip T (offset p i+p i) j.val at pos
  have up : clip T (offset p i+p i) j.val ≤ T := max_le h (min_le_left ..)
  have lo : 0 ≤ clip T (offset p i) j.val := le_max_left ..
  constructor
  · by_contra! bad; have ge : T ≤ offset p i - (j.val : K) * T := by linarith
    rw [clip,min_eq_left ge,max_eq_right h] at pos; exact pos.not_ge up
  · by_contra! bad; have ge : offset p i + p i - (j.val : K) * T ≤ 0 := by linarith
    have eq : clip T (offset p i+p i) j.val = 0 := max_eq_left ((min_le_right ..).trans ge)
    exact pos.not_ge (eq ▸ lo)

private lemma near {p : Fin n → K} {T : K} (h : 0 ≤ T) (one : ∀ i, p i ≤ T)
    {i : Fin n} {a b : Fin m} (ma : a ∈ machines p m T i) (mb : b ∈ machines p m T i) :
    b.val ≤ a.val+1 := by
  obtain ⟨start,_⟩ := live_bounds h ma; obtain ⟨_,stop⟩ := live_bounds h mb
  by_contra! bad; have sep : ((a.val:K)+2)*T ≤ (b.val:K)*T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show a.val+2 ≤ b.val by omega)) h
  linarith [one i]

/-- **Chronology of a boundary crossing.** With nonnegative row width and every job at most
one row wide, the two occupied processors of a split job
have consecutive indices. The piece in the higher-numbered row finishes no later than
the lower-numbered row's piece starts, so a job never executes in parallel with itself.

Source: the boundary construction in M. Thammawichai and E. C. Kerrigan, *Feedback Scheduling
for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*, arXiv:1606.02635v1 (2016),
[Algorithm 1 and Fig. 1](https://arxiv.org/pdf/1606.02635v1#page=4); proved here. -/
theorem migration_order {p : Fin n → K} {T : K} (h : 0 ≤ T) (one : ∀ i, p i ≤ T) {i : Fin n}
    {a b : Fin m} (ma : a ∈ machines p m T i) (mb : b ∈ machines p m T i) (lt : a < b) :
    b.val = a.val + 1 ∧ (portion p T i b).stop ≤ (portion p T i a).start := by
  have high := near h one ma mb; change a.val < b.val at lt
  exact ⟨by omega,portion_backwards h one lt⟩

/-- **At most two pieces per wrapped job.** For nonnegative row width `T`, if every job has
length at most `T`, a job occupies at most two adjacent rows. An exact boundary hit does
not add a piece.

Source: McNaughton's construction in M. Thammawichai and E. C. Kerrigan, *Feedback Scheduling
for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*, arXiv:1606.02635v1 (2016),
[Algorithm 1 and Fig. 1](https://arxiv.org/pdf/1606.02635v1#page=4); bound proved here.
Reference: R. McNaughton, *Scheduling with Deadlines and Loss Functions*, Management Science
6(1) (1959), 1–12, doi:10.1287/mnsc.6.1.1 (not read; unverified). -/
theorem pieces_le_two (p : Fin n → K) (m : ℕ) {T : K} (h : 0 ≤ T) (one : ∀ i, p i ≤ T)
    (i : Fin n) : ((wrap p m T).filter (fun s => s.job = i)).card ≤ 2 := by
  rw [job_pieces]; apply card_image_le.trans
  let A := machines p m T i; change A.card ≤ 2
  rcases A.eq_empty_or_nonempty with eq | ne
  · simp [eq]
  · let a := A.min' ne; have ma : a ∈ A := min'_mem ..
    have sub : A.image Fin.val ⊆ {a.val,a.val+1} := by
      intro k mk; obtain ⟨b,mb,rfl⟩ := mem_image.mp mk
      have low : a.val ≤ b.val := A.min'_le b mb; have high := near h one ma mb
      simp only [mem_insert,mem_singleton]; omega
    have size := card_le_card sub; rw [card_image_of_injective _ Fin.val_injective] at size
    simpa using size

/-- **Jobs with more than one piece.** This counts pieces, not distinct machines. A legal
schedule can split a job on just one machine. In the wrapped output each job has at most
one piece per machine, so there splitting is equivalent to migration. Merely ending at a
row boundary does not produce an extra piece.

Source: migrating-task convention in M. Thammawichai and E. C. Kerrigan, *Feedback Scheduling
for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*, arXiv:1606.02635v1 (2016),
[§III-B.2, Fig. 1](https://arxiv.org/pdf/1606.02635v1#page=4). -/
@[expose] def splitJobs (S : Finset (Piece n m K)) :=
  univ.filter fun i : Fin n => 1 < (S.filter (fun s => s.job = i)).card

/-- **At most `m-1` jobs are split.** Inject each split job into the internal row boundary
strictly inside its strip interval. No two original jobs contain the same boundary.

Source: bound derived here from McNaughton's strip construction as described by M. Thammawichai
and E. C. Kerrigan, *Feedback Scheduling for Energy-Efficient Real-Time Homogeneous
Multiprocessor Systems*, arXiv:1606.02635v1 (2016), [Algorithm 1, pp.
3–4](https://arxiv.org/pdf/1606.02635v1#page=3). Reference: R. McNaughton, *Scheduling with
Deadlines and Loss Functions*, Management Science 6(1) (1959), 1–12, doi:10.1287/mnsc.6.1.1 (not
read; unverified). -/
theorem splits_le (p : Fin n → K) (pos : ∀ i, 0 ≤ p i) (m : ℕ) {T : K} (h : 0 ≤ T) :
    (splitJobs (wrap p m T)).card ≤ m-1 := by
  classical
  let J := splitJobs (wrap p m T)
  have inner (i : ↥J) : ∃ r : Fin (m-1), offset p i.val < ((r.val:K)+1)*T ∧
      ((r.val:K)+1)*T < offset p i.val + p i.val := by
    have big := (mem_filter.mp i.property).2; rw [job_pieces] at big
    have two : 1 < (machines p m T i).card := big.trans_le card_image_le
    have ordered : ∃ a ∈ machines p m T i, ∃ b ∈ machines p m T i, a < b := by
      obtain ⟨a,ma,b,mb,ne⟩ := Finset.one_lt_card.mp two
      rcases lt_or_gt_of_ne ne with l | r
      · exact ⟨a,ma,b,mb,l⟩
      · exact ⟨b,mb,a,ma,r⟩
    obtain ⟨a,ma,b,mb,lt⟩ := ordered
    have first := (live_bounds h ma).1; have last := (live_bounds h mb).2
    refine ⟨⟨a.val,by have := b.isLt; change a.val < b.val at lt; omega⟩,first,?_⟩
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast
      (show a.val + 1 ≤ b.val from lt)) h) last
  choose f hf using inner
  have inj : Function.Injective f := by
    intro i j eq; by_contra diff; have neq : i.val ≠ j.val := fun same => diff (Subtype.ext same)
    rcases lt_or_gt_of_ne neq with lt | gt
    · have e := (offset_bounds p pos _).2.2 _ lt; have a := (hf i).2; rw [eq] at a
      exact (lt_irrefl _ (((hf j).1.trans a).trans_le e))
    · have e := (offset_bounds p pos _).2.2 _ gt; have a := (hf j).2; rw [← eq] at a
      exact (lt_irrefl _ (((hf i).1.trans a).trans_le e))
  simpa [J] using Fintype.card_le_of_injective f inj


/-- **Total number of emitted pieces.** A nonmigrating job emits at most one positive
piece, a migrating job at most two. Thus even if many jobs have duration zero the full
schedule needs at most `n + (m-1)` positive execution intervals.

Source: counted here from the boundary splits in M. Thammawichai and E. C. Kerrigan, *Feedback
Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [Algorithm 1, pp. 3–4](https://arxiv.org/pdf/1606.02635v1#page=3). -/
theorem pieces_le (p : Fin n → K) (pos : ∀ i, 0 ≤ p i) (m : ℕ) {T : K} (h : 0 ≤ T)
    (one : ∀ i, p i ≤ T) : (wrap p m T).card ≤ n + (m-1) := by
  let S := wrap p m T
  let count := fun i : Fin n => (S.filter (fun s => s.job = i)).card
  have localBound (i : Fin n) : count i ≤ 1 + (if i ∈ splitJobs S then 1 else 0) := by
    by_cases multi : 1 < count i
    · have mem : i ∈ splitJobs S := mem_filter.mpr ⟨mem_univ _,multi⟩
      simp only [ite_eq_left mem]; exact pieces_le_two p m h one i
    · have out : i ∉ splitJobs S := fun m => multi (mem_filter.mp m).2
      simp [out,not_lt.mp multi]
  have part : (∑ i, count i) = S.card := by
    simp only [count,card_eq_sum_ones,sum_filter]; rw [sum_comm]; simp
  calc
    S.card = ∑ i, count i := part.symm
    _ ≤ ∑ i, (1 + (if i ∈ splitJobs S then 1 else 0)) := sum_le_sum (fun i _ => localBound i)
    _ = n + (splitJobs S).card := by simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_left (splits_le p pos m h) _


/-- **Long unsplit jobs force distinct machines.** Among original jobs longer than half
the deadline, at most `m` can be left unsplit by *any* feasible piece schedule: their
single positive intervals all contain the horizon midpoint. This gives an obstruction
to solving the problem by nonpreemptive bin packing.

Source: derived here from the no-simultaneous-execution model in M. Thammawichai and E. C.
Kerrigan, *Feedback Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor
Systems*, arXiv:1606.02635v1 (2016), [§III, pp. 3–4](https://arxiv.org/pdf/1606.02635v1#page=3). -/
theorem long_unsplit_le {p : Fin n → K} {S : Finset (Piece n m K)} {T : K} (v : ValidAt p S T) :
    (univ.filter (fun i : Fin n => T/2 < p i ∧ i ∉ splitJobs S)).card ≤ m := by
  classical
  let large := univ.filter (fun i : Fin n => T/2 < p i ∧ i ∉ splitJobs S)
  have covers (i : ↥large) : ∃ s ∈ S, s.job = i.val ∧ s.start ≤ T/2 ∧ T/2 < s.stop := by
    obtain ⟨big,one⟩ := (mem_filter.mp i.property).2
    let F := S.filter (fun s => s.job = i.val)
    have single : F.card ≤ 1 := Nat.le_of_not_gt (fun bad => one (mem_filter.mpr ⟨mem_univ _,bad⟩))
    have work := v.2.2.2 i.val; change (∑ s ∈ F, (s.stop-s.start)) = p i.val at work
    rcases F.eq_empty_or_nonempty with empty | ne
    · rw [empty,sum_empty] at work; linarith [v.1]
    · obtain ⟨s,eq⟩ := card_eq_one.mp (le_antisymm single (card_pos.mpr ne))
      have fs : s ∈ F := eq ▸ mem_singleton_self _; obtain ⟨ms,job⟩ := mem_filter.mp fs
      rw [eq,sum_singleton] at work; obtain ⟨lo,_,hi⟩ := v.2.1 s ms
      exact ⟨s,ms,job,by linarith,by linarith⟩
  choose f mem job active using covers
  have inj : Function.Injective (fun i : ↥large => (f i).machine) := by
    intro i j eq; by_contra diff
    have distinct : f i ≠ f j := fun same => diff (Subtype.ext ((job i).symm.trans (same ▸ job j)))
    exact (v.concurrent (mem i) (mem j) distinct (active i) (active j)).1 eq
  change large.card ≤ m
  simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective _ inj

end Cslib.Scheduling.McNaughton
