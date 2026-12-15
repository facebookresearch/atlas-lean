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
section of a lower-priority job when it has to wait for that job to leave the section in order
to continue. This module states that relation and the three sets of critical sections built
from it: `blockers` (βᵢⱼ), `maximalBlockers` (β*ᵢⱼ) and `maximalBlockerUnion` (β*ᵢ).

Waiting is read off the operational semantics of
`CSLibExt.Scheduling.RealTime.SemaphoreBlocking`: an admissible one-processor schedule, jobs
dispatched by current priority and then first come, first served, and no job suspending itself.

The paper's phrase is a necessity: the victim cannot continue *unless* the owner leaves the
section. So a blocking episode asks that on every relaxed continuation from the boundary along
which the victim advances at all, the owner has passed the section's `V`, and that such a
continuation exists at all. Together these exclude a section the victim merely sits through,
whose exit it does not need, and a section held while the victim cannot move for other reasons,
as inside a deadlock, where necessity alone would hold of anything. Blocking that reaches the
victim through a chain of other jobs is included, as the paper's transitive inheritance
requires.

The relaxation `ProtectedMove` is the one the imported module uses: it drops ordinary processor
competition and release gates, so necessity under it is a sufficient test rather than an exact
one. A section that fails it is not thereby shown to be harmless.

Priority inversion is what makes the relation interesting: only a *strictly* higher-priority
victim counts, so waiting for a job of higher or equal priority that arrived earlier is not
blocking. Ranks are numbers with smaller meaning more urgent, so the victim's rank is strictly
the smaller one.

Inner sections of a nest are *not* filtered out here. Where the victim needs the enclosing
lock, proper nesting puts the inner `V` before the outer one, so the inner section is in βᵢⱼ
too; β*ᵢⱼ is what drops it, which is the role the paper gives β*: it "eliminates redundant
inner critical sections".

## Main definitions

* `Cslib.Scheduling.RealTime.Semaphore.HeldAt`: the owner is inside a section at a boundary.
* `Cslib.Scheduling.RealTime.Semaphore.BlockedAt`: one blocking episode at a boundary of an
  admissible run.
* `Cslib.Scheduling.RealTime.Semaphore.blockers`: βᵢⱼ, the critical sections of job `j` that can
  block job `i`.
* `Cslib.Scheduling.RealTime.Semaphore.BlockedThrough`: blocking by job `j` through a named
  semaphore.
* `Cslib.Scheduling.RealTime.Semaphore.maximalBlockers`: β*ᵢⱼ, the inclusion-maximal elements
  of βᵢⱼ.
* `Cslib.Scheduling.RealTime.Semaphore.maximalBlockerUnion`: β*ᵢ, the union of the β*ᵢⱼ over the
  lower-priority jobs, keeping each section's owner.

## Main results

* `Cslib.Scheduling.RealTime.Semaphore.lower_of_mem_blockers`: a blocking section belongs to a
  job listed later and strictly less urgent.
* `Cslib.Scheduling.RealTime.Semaphore.not_inside_of_maximalBlockers`: no two inclusion-maximal
  blocking sections of one job are properly nested.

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

/-- **One blocking episode.** At a boundary of an admissible run, the released and unfinished
job `i` is blocked by the `k`-th critical section of job `j`: job `j` is strictly less urgent
and is inside the section, and job `i` cannot continue unless job `j` leaves it, in the sense
that every relaxed continuation along which `i` advances has `j` past the section's `V`.

This renders the paper's "`J` has to wait for `Jᵢ` to exit `z_{i,j}` in order to continue
execution" as the necessity it states. Necessity, rather than the weaker condition that leaving
the section lets `i` proceed: a victim reached through a chain of jobs — `i` waits on a lock
held by `j'`, which waits on this section — still cannot continue without this exit, and the
paper counts that, its inheritance being transitive.

Necessity alone is not enough: where no continuation lets `i` advance, as inside a deadlock,
it holds of every section every less urgent job happens to hold, however unrelated. So an
episode also asks for a continuation on which `i` does advance, and blocking that exists only
inside a deadlock is thereby excluded.

Waiting for a job of higher or equal priority is excluded by `w.base i < w.base j`, since a
smaller rank means a more urgent job.

Both conditions are read through the `ProtectedMove` relaxation, which drops ordinary processor
competition and release gates, so membership is evidence of blocking rather than a complete
list of it: a protocol whose guards reach instructions other than `P` can admit a relaxed
escape that the scheduler itself would not.

Source: [L. Sha, R. Rajkumar and J. P. Lehoczky, *Priority Inheritance Protocols: An Approach to
Real-Time Synchronization* (§II, p. 1176)][sha1990priority]. -/
def BlockedAt (a : Arrivals n) (s : Schedule (Fin n)) (t : ℕ) (i j : Fin n)
    (k : Fin (w.code j).count) : Prop :=
  Admissible w π a s t ∧ w.base i < w.base j ∧
    (a.time i ≤ t ∧ service s t i < (w.code i).length) ∧ HeldAt w s t j k ∧
    (∃ y, Relation.ReflTransGen (ProtectedMove w π a) (service s t) y ∧ service s t i < y i) ∧
    ∀ y, Relation.ReflTransGen (ProtectedMove w π a) (service s t) y →
      service s t i < y i → ((w.code j).sec k).leave < y j

/-- **βᵢⱼ**: the critical sections of job `j` that can block job `i`, over all arrivals and
admissible schedules, with the programs and the protocol fixed.

Membership is read through the relaxation `BlockedAt` uses, so it is evidence that the section
can block `i`, not a complete list of the sections that can.

Source: [L. Sha, R. Rajkumar and J. P. Lehoczky, *Priority Inheritance Protocols: An Approach to
Real-Time Synchronization* (§II, p. 1177)][sha1990priority]. -/
def blockers (i j : Fin n) : Set (Fin (w.code j).count) :=
  {k | ∃ (a : Arrivals n) (s : Schedule (Fin n)) (t : ℕ), BlockedAt w π a s t i j k}

/-- Job `i` can be blocked by job `j` **through** the semaphore `r`: some section of `j` that can
block `i` is guarded by `r`.

Source: [L. Sha, R. Rajkumar and J. P. Lehoczky, *Priority Inheritance Protocols: An Approach to
Real-Time Synchronization* (§II, p. 1176)][sha1990priority]. -/
def BlockedThrough (i j : Fin n) (r : R) : Prop :=
  ∃ k ∈ blockers w π i j, ((w.code j).sec k).lock = r

/-- **β*ᵢⱼ**: the inclusion-maximal elements of βᵢⱼ, the longest critical sections of job `j`
that can block job `i`. A section is discarded only when it lies strictly inside another section
that can also block `i`; this is what removes the redundant inner sections of a nest.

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

/-- A blocking section belongs to a job of strictly lower priority, hence one listed later. The
later index alone does not suffice, since the listing allows ties. -/
theorem lower_of_mem_blockers {i j : Fin n} {k : Fin (w.code j).count}
    (h : k ∈ blockers w π i j) : i < j ∧ w.base i < w.base j := by
  obtain ⟨_, _, _, hb⟩ := h
  have lt := hb.2.1
  exact ⟨lt_of_not_ge fun hj => absurd (w.numbered hj) (not_le_of_gt lt), lt⟩

/-- No inclusion-maximal blocking section lies strictly inside another one of the same job. -/
theorem not_inside_of_maximalBlockers {i j : Fin n} {k l : Fin (w.code j).count}
    (hk : k ∈ maximalBlockers w π i j) (hl : l ∈ maximalBlockers w π i j) :
    ¬ ((w.code j).sec k).Inside ((w.code j).sec l) := hk.2 l hl.1

end Cslib.Scheduling.RealTime.Semaphore
