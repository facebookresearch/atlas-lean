/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Scheduling.RealTime.SemaphoreBlocking

/-!
# Blocking and the sets βᵢⱼ, β*ᵢⱼ and β*ᵢ

In the resource-access model of Sha, Rajkumar and Lehoczky, a job is *blocked* by a critical
section of a lower-priority job when it has to wait for that job to leave the section before it
can continue. This module states that relation and the three sets of critical sections built
from it: `blockers` (βᵢⱼ), `maximalBlockers` (β*ᵢⱼ) and `maximalBlockerUnion` (β*ᵢ).

Waiting is read off the operational semantics of
`CSLibExt.Scheduling.RealTime.SemaphoreBlocking`: an admissible one-processor schedule, jobs
dispatched by current priority and then first come, first served, and no job suspending itself.
A blocking episode runs from a boundary at which the owner holds the section to the boundary at
which it leaves, and the victim executes no instruction in between.

Priority inversion is what makes the relation interesting: only a *strictly* higher-priority
victim counts, so waiting for a job of higher or equal priority that arrived earlier is not
blocking. Ranks are numbers with smaller meaning more urgent, so the victim's rank is strictly
the smaller one.

These are the paper's sets, defined from actual waiting. They are not the sufficient
certificates of `certifiedBlockers` in the imported module, which that module states are not
identified with βᵢⱼ: a certificate is evidence of a forced exit, while membership here requires
an admissible execution in which the victim really waits out the section.

## Main definitions

* `Cslib.Scheduling.RealTime.Semaphore.BlockedAt`: one blocking episode, from the boundary where
  waiting starts to the boundary where the owner leaves the section.
* `Cslib.Scheduling.RealTime.Semaphore.blockers`: βᵢⱼ, the critical sections of job `j` that can
  block job `i`.
* `Cslib.Scheduling.RealTime.Semaphore.BlockedThrough`: blocking by job `j` through a named
  semaphore.
* `Cslib.Scheduling.RealTime.Semaphore.maximalBlockers`: β*ᵢⱼ, the inclusion-maximal elements
  of βᵢⱼ.
* `Cslib.Scheduling.RealTime.Semaphore.maximalBlockerUnion`: β*ᵢ, the union of the β*ᵢⱼ over the
  lower-priority jobs, keeping each section's owner.

## References

* [L. Sha, R. Rajkumar and J. P. Lehoczky, *Priority Inheritance Protocols: An Approach to
  Real-Time Synchronization* (§II, pp. 1176–1177)][sha1990priority]
-/

@[expose] public section

namespace Cslib.Scheduling.RealTime.Semaphore

variable {R T : Type*} {n : ℕ} (w : Workload T R n) (π : Protocol R)

/-- The owner of a section is inside it at the boundary before slot `t`: its program counter has
passed the `P` and has not yet passed the matching `V`. -/
abbrev HeldAt (s : Schedule (Fin n)) (t : ℕ) (j : Fin n) (k : Fin (w.code j).count) : Prop :=
  ((w.code j).sec k).Held (service s t j)

/-- A job is pending at a boundary when it has been released and has instructions left. A job
that has finished is not waiting for anything.

Source: [L. Sha, R. Rajkumar and J. P. Lehoczky, *Priority Inheritance Protocols: An Approach to
Real-Time Synchronization* (§II, p. 1176)][sha1990priority]. -/
abbrev Pending (a : Arrivals n) (s : Schedule (Fin n)) (t : ℕ) (i : Fin n) : Prop :=
  a.time i ≤ t ∧ service s t i < (w.code i).length

/-- **One blocking episode.** In an admissible execution, the pending job `i` is blocked by the
`k`-th critical section of job `j` over the slots `[t, e)`: job `j` has strictly lower priority,
holds the section throughout those slots and has left it at `e`, job `i` executes no instruction
in any of them, and at `e` job `i` can continue. This is the paper's "`J` has to wait for `Jⱼ`
to exit the section in order to continue", read on the one-processor semantics.

The last condition is what ties the wait to *this* section. Without it an inner section of a
nest would qualify whenever the victim happens to be waiting on the enclosing one: the victim
would sit still across the inner section's whole lifetime while in fact waiting for the outer
lock, which its exit does not release. Requiring the victim to be able to continue once the
section is left keeps exactly the sections whose exit is what it waits for.

Waiting for a job of higher or equal priority is excluded by `w.base i < w.base j`, since a
smaller rank means a more urgent job.

Source: [L. Sha, R. Rajkumar and J. P. Lehoczky, *Priority Inheritance Protocols: An Approach to
Real-Time Synchronization* (§II, p. 1176)][sha1990priority]. -/
def BlockedAt (a : Arrivals n) (s : Schedule (Fin n)) (t e : ℕ) (i j : Fin n)
    (k : Fin (w.code j).count) : Prop :=
  Admissible w π a s e ∧ w.base i < w.base j ∧ Pending w a s t i ∧ t < e ∧
    ¬ HeldAt w s e j k ∧ Enabled w π (service s e) i ∧
    ∀ u, t ≤ u → u < e → HeldAt w s u j k ∧ s u ≠ some i

/-- **βᵢⱼ**: the critical sections of job `j` that can block job `i`, over all arrivals and
admissible schedules, with the programs and the protocol fixed.

Source: [L. Sha, R. Rajkumar and J. P. Lehoczky, *Priority Inheritance Protocols: An Approach to
Real-Time Synchronization* (§II, p. 1177)][sha1990priority]. -/
def blockers (i j : Fin n) : Set (Fin (w.code j).count) :=
  {k | ∃ (a : Arrivals n) (s : Schedule (Fin n)) (t e : ℕ), BlockedAt w π a s t e i j k}

/-- Job `i` can be blocked by job `j` **through** the semaphore `r`: some section of `j` that can
block `i` is guarded by `r`.

Source: [L. Sha, R. Rajkumar and J. P. Lehoczky, *Priority Inheritance Protocols: An Approach to
Real-Time Synchronization* (§II, p. 1177)][sha1990priority]. -/
def BlockedThrough (i j : Fin n) (r : R) : Prop :=
  ∃ k ∈ blockers w π i j, ((w.code j).sec k).lock = r

/-- **β*ᵢⱼ**: the inclusion-maximal elements of βᵢⱼ, the longest critical sections of job `j`
that can block job `i`. A section is discarded only when it lies strictly inside another section
that can also block `i`.

Source: [L. Sha, R. Rajkumar and J. P. Lehoczky, *Priority Inheritance Protocols: An Approach to
Real-Time Synchronization* (§II, p. 1177)][sha1990priority]. -/
def maximalBlockers (i j : Fin n) : Set (Fin (w.code j).count) :=
  {k | k ∈ blockers w π i j ∧
    ∀ l ∈ blockers w π i j, ¬ ((w.code j).sec k).Inside ((w.code j).sec l)}

/-- **β*ᵢ**: the union of the β*ᵢⱼ over the jobs `j`, keeping the owner of each section, so that
occurrences of different jobs stay distinct. A job that is not strictly below `i` in priority
contributes nothing, by `lower_of_mem_blockers`.

Source: [L. Sha, R. Rajkumar and J. P. Lehoczky, *Priority Inheritance Protocols: An Approach to
Real-Time Synchronization* (§II, p. 1177)][sha1990priority]. -/
def maximalBlockerUnion (i : Fin n) : Set ((j : Fin n) × Fin (w.code j).count) :=
  {z | z.2 ∈ maximalBlockers w π i z.1}

variable {w π}

/-- Membership in βᵢⱼ is witnessed by a single blocking episode. This unpacks the definition. -/
theorem mem_blockers_iff {i j : Fin n} {k : Fin (w.code j).count} :
    k ∈ blockers w π i j ↔ ∃ a s t e, BlockedAt w π a s t e i j k := Iff.rfl

/-- A blocking section belongs to a job of strictly lower priority, hence one listed later. The
later index alone does not suffice, since the listing allows ties. -/
theorem lower_of_mem_blockers {i j : Fin n} {k : Fin (w.code j).count}
    (h : k ∈ blockers w π i j) : i < j ∧ w.base i < w.base j := by
  obtain ⟨_, _, _, _, hb⟩ := h
  have lt := hb.2.1
  exact ⟨lt_of_not_ge fun hj => absurd (w.numbered hj) (not_le_of_gt lt), lt⟩

/-- β*ᵢⱼ is contained in βᵢⱼ. -/
theorem maximalBlockers_subset (i j : Fin n) : maximalBlockers w π i j ⊆ blockers w π i j :=
  fun _ hk => hk.1

/-- No inclusion-maximal blocking section lies strictly inside another one of the same job. -/
theorem not_inside_of_maximalBlockers {i j : Fin n} {k l : Fin (w.code j).count}
    (hk : k ∈ maximalBlockers w π i j) (hl : l ∈ maximalBlockers w π i j) :
    ¬ ((w.code j).sec k).Inside ((w.code j).sec l) := hk.2 l hl.1

/-- A section of β*ᵢ belongs to a job of strictly lower priority than `i`. -/
theorem lower_of_mem_maximalBlockerUnion {i : Fin n}
    {z : (j : Fin n) × Fin (w.code j).count} (h : z ∈ maximalBlockerUnion w π i) :
    i < z.1 ∧ w.base i < w.base z.1 := lower_of_mem_blockers h.1

/-- The victim of a blocking episode runs in no slot of it, in particular at its first slot. -/
theorem not_scheduled_of_blockedAt {a : Arrivals n} {s : Schedule (Fin n)} {t e : ℕ}
    {i j : Fin n} {k : Fin (w.code j).count} (h : BlockedAt w π a s t e i j k) :
    s t ≠ some i := (h.2.2.2.2.2.2 t le_rfl h.2.2.2.1).2

/-- The owner holds the section at the first slot of a blocking episode. -/
theorem heldAt_of_blockedAt {a : Arrivals n} {s : Schedule (Fin n)} {t e : ℕ}
    {i j : Fin n} {k : Fin (w.code j).count} (h : BlockedAt w π a s t e i j k) :
    HeldAt w s t j k := (h.2.2.2.2.2.2 t le_rfl h.2.2.2.1).1

/-- A blocking episode ends: the owner has left the section at `e`, so the wait is finite. -/
theorem not_heldAt_end_of_blockedAt {a : Arrivals n} {s : Schedule (Fin n)} {t e : ℕ}
    {i j : Fin n} {k : Fin (w.code j).count} (h : BlockedAt w π a s t e i j k) :
    ¬ HeldAt w s e j k := h.2.2.2.2.1

/-- Once the owner has left the section, the victim can continue: the exit is what it waited
for. This is the condition that excludes an inner section of a nest the victim does not want. -/
theorem enabled_end_of_blockedAt {a : Arrivals n} {s : Schedule (Fin n)} {t e : ℕ}
    {i j : Fin n} {k : Fin (w.code j).count} (h : BlockedAt w π a s t e i j k) :
    Enabled w π (service s e) i := h.2.2.2.2.2.1

/-- Blocking through a semaphore is witnessed by a section of βᵢⱼ carrying that name. -/
theorem blockedThrough_iff {i j : Fin n} {r : R} :
    BlockedThrough w π i j r ↔ ∃ k ∈ blockers w π i j, ((w.code j).sec k).lock = r := Iff.rfl

end Cslib.Scheduling.RealTime.Semaphore
