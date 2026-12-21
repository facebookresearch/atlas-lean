/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.ParallelMachines.McNaughton.Migrations
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.Positivity

/-!
# Minimum preemptive makespan on identical processors

For independent jobs available at time zero on `m > 0` identical processors, the maximum
of the longest job and average machine load is a sharp makespan, not just a relaxation.
The schedule returned by the wrap rule is a finite set of positive labeled intervals.
-/

public section

namespace Cslib.Scheduling.McNaughton

open Finset
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n m : ℕ}

/-- **Actual makespan of a finite schedule.** Take the largest finish time with zero
included, so the empty schedule has makespan zero.

Source: the finite-piece completion horizon for the wrap schedule of M. Thammawichai and E. C.
Kerrigan, *Feedback Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor
Systems*, arXiv:1606.02635v1 (2016), [Algorithm 1, pp.
3–4](https://arxiv.org/pdf/1606.02635v1#page=3). -/
@[expose] def makespan (S : Finset (Piece n m K)) : K :=
  (insert 0 (S.image Piece.stop)).max' (insert_nonempty ..)

omit [IsStrictOrderedRing K] in
/-- **A makespan bound is exactly a bound on all finish times and on zero.**
The statement applies even if the finite collection is empty.

Source: proved here for the timed-piece convention in M. Thammawichai and E. C. Kerrigan,
*Feedback Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [§III](https://arxiv.org/pdf/1606.02635v1#page=3). -/
theorem makespan_le_iff (S : Finset (Piece n m K)) (T : K) :
    makespan S ≤ T ↔ 0 ≤ T ∧ ∀ s ∈ S, s.stop ≤ T := by
  simp [makespan,Finset.max'_le_iff]

omit [IsStrictOrderedRing K] in
/-- **A legal plan is legal at its actual makespan.** Any slack after its final piece
can be removed without changing service or feasibility.

Source: derived here for the finite-piece model of M. Thammawichai and E. C. Kerrigan, *Feedback
Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [§III](https://arxiv.org/pdf/1606.02635v1#page=3). -/
theorem ValidAt.tighten {p : Fin n → K} {S : Finset (Piece n m K)} {T : K} (v : ValidAt p S T) :
    ValidAt p S (makespan S) := by
  obtain ⟨nonneg,last⟩ := (makespan_le_iff S _).mp le_rfl
  exact ⟨nonneg,fun s m => ⟨(v.2.1 s m).1,(v.2.1 s m).2.1,last s m⟩,v.2.2⟩

/-- **McNaughton's minimum-makespan algorithm.** With nonnegative job durations and a
positive machine count, the returned horizon is optimal and the pieces attain it.
This raw function does not validate either condition. Use `checked` for rational input
that may be invalid.

Source: R. McNaughton, *Scheduling with Deadlines and Loss Functions*, Management Science 6(1)
(1959), 1–12, doi:10.1287/mnsc.6.1.1 (not read; unverified), wrap rule as described in M.
Thammawichai and E. C. Kerrigan, *Feedback Scheduling for Energy-Efficient Real-Time Homogeneous
Multiprocessor Systems*, arXiv:1606.02635v1 (2016), [Algorithm 1 and Fig.
1](https://arxiv.org/pdf/1606.02635v1#page=4). -/
@[expose] def solve (p : Fin n → K) (m : ℕ) : K × Finset (Piece n m K) :=
  let T := horizon p m; (T,wrap p m T)

private theorem at_horizon (p : Fin n → K) (pos : ∀ i, 0 ≤ p i) (hm : 0 < m) :
    ValidAt p (solve p m).2 (horizon p m) := by
  let T := horizon p m
  have lanes : (0:K) < m := by exact_mod_cast hm
  have ℓ : longest p ≤ T := le_max_left ..
  obtain ⟨nonneg,one⟩ := (longest_le_iff _ _).mp ℓ
  have all : (∑ i, p i) / (m : K) ≤ T := le_max_right ..
  exact wrap_valid _ pos _ _ nonneg one ((mul_comm T (m : K)) ▸ (div_le_iff₀ lanes).mp all)

/-- **Attained global minimum over arbitrary feasible timed schedules.** For nonnegative
job lengths and at least one machine, the pieces attain the returned horizon. No feasible plan of
any finite subdivision can have a smaller makespan. At most `m-1` original jobs split
and no job has more than two pieces. These statements include zero and empty workloads.

Source: wrap algorithm of R. McNaughton, *Scheduling with Deadlines and Loss Functions*,
Management Science 6(1) (1959), 1–12, doi:10.1287/mnsc.6.1.1 (not read; unverified), described
by M. Thammawichai and E. C. Kerrigan, *Feedback Scheduling for Energy-Efficient Real-Time
Homogeneous Multiprocessor Systems*, arXiv:1606.02635v1 (2016), [§III-B.2, Algorithm
1](https://arxiv.org/pdf/1606.02635v1#page=3); sharpness and split counts proved here. -/
theorem solve_spec (p : Fin n → K) (pos : ∀ i, 0 ≤ p i) (m : ℕ) (hm : 0 < m) :
    let (T,S) := solve p m
    ValidAt p S T ∧ makespan S = T ∧
    IsLeast {c | ∃ A : Finset (Piece n m K), ValidAt p A c ∧ makespan A = c} T ∧
    (splitJobs S).card ≤ m-1 ∧ ∀ i : Fin n, (S.filter (fun s => s.job = i)).card ≤ 2 := by
  have v : ValidAt p (solve p m).2 (horizon p m) := at_horizon p pos hm
  have tight := le_antisymm ((makespan_le_iff _ _).mpr ⟨v.1,fun s ms => (v.2.1 s ms).2.2⟩)
    (lower_bound hm v.tighten)
  exact ⟨v,tight,⟨⟨_,v,tight⟩,fun _ ⟨_,legal,_⟩ => lower_bound hm legal⟩,
    splits_le p pos m v.1,pieces_le_two p m v.1 (capacity_bounds v).1⟩

/-- **Meeting a deadline.** For nonnegative workloads on a positive number of identical
machines, a feasible preemptive schedule by `D` exists exactly when the computed horizon
is at most `D`. Negative deadlines are excluded by feasibility, including for no jobs.

Source: decision consequence proved here for McNaughton's construction as presented by M.
Thammawichai and E. C. Kerrigan, *Feedback Scheduling for Energy-Efficient Real-Time Homogeneous
Multiprocessor Systems*, arXiv:1606.02635v1 (2016),
[§III-B.2](https://arxiv.org/pdf/1606.02635v1#page=3). Reference: R. McNaughton, *Scheduling
with Deadlines and Loss Functions*, Management Science 6(1) (1959), 1–12, doi:10.1287/mnsc.6.1.1
(not read; unverified). -/
theorem deadline_iff (p : Fin n → K) (pos : ∀ i, 0 ≤ p i) (hm : 0 < m) (D : K) :
    (∃ S : Finset (Piece n m K), ValidAt p S D) ↔ horizon p m ≤ D := by
  constructor
  · rintro ⟨S,ok⟩; exact lower_bound hm ok
  · intro fits; have v := at_horizon p pos hm
    exact ⟨_,v.1.trans fits,fun s ms =>
      ⟨(v.2.1 s ms).1,(v.2.1 s ms).2.1,((v.2.1 s ms).2.2).trans fits⟩,v.2.2⟩


/-- **Validated minimum-makespan schedule for rational durations.** Return `none` on zero
processors or a negative workload, otherwise the exact rational horizon and positive
pieces. Zero-length jobs on positive machine counts are valid, not an input error.

Source: computed here from McNaughton's wrap rule, as described by M. Thammawichai and E. C.
Kerrigan, *Feedback Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor
Systems*, arXiv:1606.02635v1 (2016), [Algorithm 1](https://arxiv.org/pdf/1606.02635v1#page=3).
Reference: R. McNaughton, *Scheduling with Deadlines and Loss Functions*, Management Science
6(1) (1959), 1–12, doi:10.1287/mnsc.6.1.1 (not read; unverified). -/
@[expose] def checked (jobs : Vector ℚ n) (m : ℕ) : Option (ℚ × Finset (Piece n m ℚ)) :=
  let p := fun i : Fin n => jobs[i.val]
  if 0 < m ∧ ∀ i, 0 ≤ p i then some (solve p m) else none

/-- **Exact acceptance and output of the rational scheduler.** On acceptance the
piece set and its claimed time are the same optimum certified by `solve_spec`.

Source: validation here for the unit-speed wrap model of M. Thammawichai and E. C. Kerrigan,
*Feedback Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [§III](https://arxiv.org/pdf/1606.02635v1#page=3). -/
theorem checked_iff (jobs : Vector ℚ n) (m : ℕ) (out : ℚ × Finset (Piece n m ℚ)) :
    checked jobs m = some out ↔ (0 < m ∧ ∀ i : Fin n, 0 ≤ jobs[i.val]) ∧
      solve (fun i : Fin n => jobs[i.val]) m = out := by
  unfold checked; dsimp only; split
  next ok => exact ⟨fun h => ⟨ok,Option.some.inj h⟩,fun h => congrArg some h.2⟩
  next bad =>
    constructor
    · intro h; cases h
    · intro h; exact (bad h.1).elim

end Cslib.Scheduling.McNaughton
