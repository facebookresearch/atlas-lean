/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.RealTime.SemaphoreBlockingSets
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Blocking episodes and the sets βᵢⱼ, β*ᵢⱼ and β*ᵢ

Concrete clients for the blocking relation and the blocking sets of L. Sha, R. Rajkumar and
J. P. Lehoczky, “Priority Inheritance Protocols: An Approach to Real-Time Synchronization”,
IEEE Transactions on Computers 39(9), 1990, §II, pp. 1176–1177.

One workload carries both the positive and the negative case. A high-priority job requests the
outer semaphore of a nest held by a low-priority job: the outer section blocks it, and the inner
section does not, even though the victim stands still for the whole of the inner section's life.
Leaving the inner section does not let the victim continue, so it is not what the victim waits
for. `maximalBlockers` then keeps the outer section alone, and keeping the owner in
`maximalBlockerUnion` distinguishes sections of different jobs with the same index.
-/

namespace Cslib.Scheduling.RealTime.Semaphore.BlockingSetTests

-- P(S), V(S): the victim wants the outer semaphore.
private abbrev wantS : Program Bool where
  length := 2
  count := 1
  sec := fun _ => ⟨false, 0, 1⟩
  bounds := by decide
  ordered := fun k l h => (not_lt_of_ge (le_of_eq (Subsingleton.elim _ _)) h).elim

-- P(S), P(T), work, V(T), V(S): section 0 is S, section 1 is the nested T.
private abbrev nest : Program Bool where
  length := 5
  count := 2
  sec := fun k => if k = 0 then ⟨false, 0, 4⟩ else ⟨true, 1, 3⟩
  bounds := by decide
  ordered := by decide

private abbrev pair (high low : Program Bool) : Workload (Fin 2) Bool 2 :=
  ⟨id, Fin.val, Fin.cases high (fun _ => low), fun _ _ h => h⟩

private def arrive {n} (t : Fin n → ℕ) : Arrivals n :=
  ⟨t, Fin.val, fun _ _ _ eq => Fin.ext eq⟩

/-- The victim is released at slot 2, by which time the low job holds both semaphores. -/
private def late2 : Arrivals 2 := arrive (fun i => if i = 0 then 2 else 0)

/-- The low-priority job runs in every slot; the victim never gets the processor. -/
private abbrev lowRuns : Schedule (Fin 2) := fun _ => some 1

private abbrev work := pair wantS nest
private instance : NeZero (work.code 1).count := ⟨by decide⟩

example : (List.range 5).map nest.instruction =
    [.acquire false, .acquire true, .cpu, .release true, .release false] := by decide

example : Admissible work .ordinary late2 lowRuns 5 := by decide

/-- The outer section S holds from slot 1 through slot 4 and is gone at slot 5, when the victim
can finally take its `P(S)`. -/
private theorem outer_blockedAt : BlockedAt work .ordinary late2 lowRuns 2 5 0 1 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro u h2 h5
  interval_cases u <;> exact ⟨by decide, by decide⟩

/-- No section of the low job strictly contains the outer one, whether or not it blocks. -/
private theorem no_outer_inside (l : Fin (work.code 1).count) :
    ¬ ((work.code 1).sec 0).Inside ((work.code 1).sec l) := by
  fin_cases l <;> decide

/-- The outer section is in βᵢⱼ. -/
private theorem outer_mem : 0 ∈ blockers work .ordinary 0 1 :=
  ⟨late2, lowRuns, 2, 5, outer_blockedAt⟩

/-- Blocking through the outer semaphore. -/
example : BlockedThrough work .ordinary 0 1 false := ⟨0, outer_mem, rfl⟩

/-- The victim really does stand still for the whole life of the inner section T, from slot 2
to slot 4: every clause of a blocking episode holds there except the last one. -/
example : ∀ u, 2 ≤ u → u < 4 → HeldAt work lowRuns u 1 1 ∧ lowRuns u ≠ some 0 := by
  intro u h2 h4
  interval_cases u <;> exact ⟨by decide, by decide⟩

/-- Yet leaving T does not let the victim continue, since the victim wants S and S is still
held. This is the clause that keeps the inner section out of βᵢⱼ. -/
example : ¬ Enabled work .ordinary (service lowRuns 4) 0 := by decide

/-- No blocking episode of the inner section ends at slot 4. -/
example : ¬ BlockedAt work .ordinary late2 lowRuns 2 4 0 1 1 := by
  intro h
  exact absurd (enabled_end_of_blockedAt h) (by decide)

/-- A job never blocks itself, nor does a job of equal or higher priority block another: the
victim's rank must be strictly the smaller one. -/
example : ∀ (a : Arrivals 2) (s : Schedule (Fin 2)) (t e : ℕ) (k : Fin (work.code 1).count),
    ¬ BlockedAt work .ordinary a s t e 1 1 k := fun _ _ _ _ _ h => absurd h.2.1 (by decide)

/-- An owner of a blocking section is listed later and is strictly less urgent. -/
example : (0 : Fin 2) < 1 ∧ work.base 0 < work.base 1 := lower_of_mem_blockers outer_mem

/-- β*ᵢⱼ keeps the outer section and drops the inner one, which is not in βᵢⱼ at all. -/
example : 0 ∈ maximalBlockers work .ordinary 0 1 :=
  ⟨outer_mem, fun l _ => no_outer_inside l⟩

/-- β*ᵢ keeps the owner of each section. -/
example : (⟨1, 0⟩ : (j : Fin 2) × Fin (work.code j).count) ∈
    maximalBlockerUnion work .ordinary 0 :=
  ⟨outer_mem, fun l _ => no_outer_inside l⟩

/-- Reading the owner back out of β*ᵢ. -/
example : (0 : Fin 2) < 1 ∧ work.base 0 < work.base 1 :=
  lower_of_mem_maximalBlockerUnion
    (z := ⟨1, 0⟩) ⟨outer_mem, fun l _ => no_outer_inside l⟩

end Cslib.Scheduling.RealTime.Semaphore.BlockingSetTests
