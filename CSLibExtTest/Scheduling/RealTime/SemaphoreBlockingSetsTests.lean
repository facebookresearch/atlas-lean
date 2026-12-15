/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Scheduling.RealTime.SemaphoreBlockingSets
import Mathlib.Tactic.FinCases

/-!
# Blocking episodes and the sets βᵢⱼ, β*ᵢⱼ and β*ᵢ

Concrete clients for the blocking relation and the blocking sets of L. Sha, R. Rajkumar and
J. P. Lehoczky, “Priority Inheritance Protocols: An Approach to Real-Time Synchronization”,
IEEE Transactions on Computers 39(9), 1990, §II, pp. 1176–1177.

A high-priority job requests the outer semaphore of a nest held by a low-priority job. Both
sections of the nest block it: proper nesting puts the inner `V` before the outer one, so the
victim cannot reach its `P` without the inner section being left either. β*ᵢⱼ then keeps the
outer section alone, which is the paper's "eliminates redundant inner critical sections".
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

example : Admissible work .ordinary late2 lowRuns 2 := by decide

/-- At the boundary the victim stands at its `P(S)` and the owner is three instructions into
the nest, inside both sections. -/
private theorem svc0 : service lowRuns 2 0 = 0 := rfl
private theorem svc1 : service lowRuns 2 1 = 2 := rfl

/-- **The necessity at the heart of a blocking episode.** From this boundary, the victim can
advance only once the owner has passed its outer `V` at address 4. The victim's single next
instruction is `P(S)`, so a relaxed step of the victim needs `S` free, and the owner holds `S`
for every counter in `(0, 4]`. -/
private theorem needs_exit (y : Fin 2 → ℕ)
    (path : Relation.ReflTransGen (ProtectedMove work .ordinary late2) (service lowRuns 2) y)
    (prog : service lowRuns 2 0 < y 0) : 4 < y 1 := by
  induction path with
  | refl => exact absurd prog (lt_irrefl _)
  | @tail b c path step ih =>
    obtain ⟨q, en, rfl, _⟩ := step
    by_cases moved : service lowRuns 2 0 < b 0
    · have hb := ih moved
      rcases eq_or_ne q 1 with rfl | hq
      · simp only [advance, Function.update_self]; omega
      · simp only [advance, Function.update_of_ne (Ne.symm hq)]; exact hb
    · -- the victim has not moved yet, so this step is its own and it is enabled at `b`
      have m0 := service_mono_of_protectedPath path 0
      have hb0 : b 0 = 0 := by rw [svc0] at m0 moved; omega
      have hq0 : q = 0 := by
        by_contra hq
        rw [advance, Function.update_of_ne (Ne.symm hq)] at prog
        exact moved prog
      subst hq0
      -- `Enabled` at `b` forbids the owner from holding `S`
      have hb1 : ¬ (0 < b 1 ∧ b 1 ≤ 4) := fun held =>
        en.2 1 (by decide) 0 held (by rw [hb0]; decide)
      have m1 := service_mono_of_protectedPath path 1
      rw [svc1] at m1
      simp only [advance, Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
      omega

/-- One relaxed step of a job that is enabled. For the ordinary protocol the precedence side
condition is vacuous, since every job's current rank is its base rank. -/
private theorem mv {x : Fin 2 → ℕ} (i : Fin 2) (h : Enabled work .ordinary x i) :
    ProtectedMove work .ordinary late2 x (advance x i) :=
  ordinary_protectedMove.mpr ⟨i, h, rfl⟩

/-- **The victim is not merely stuck.** The owner can run out of the nest, after which the
victim takes its `P(S)`. Without such a witness the necessity above would hold of any held
section at a deadlock. -/
private theorem progress :
    ∃ y, Relation.ReflTransGen (ProtectedMove work .ordinary late2) (service lowRuns 2) y ∧
      service lowRuns 2 0 < y 0 := by
  refine ⟨advance (advance (advance (advance (service lowRuns 2) 1) 1) 1) 0, ?_, by decide⟩
  exact (((Relation.ReflTransGen.single (mv 1 (by decide))).tail (mv 1 (by decide))).tail
    (mv 1 (by decide))).tail (mv 0 (by decide))

/-- The outer section S blocks the victim. -/
private theorem outer_blockedAt : BlockedAt work .ordinary late2 lowRuns 2 0 1 0 := by
  refine ⟨by decide, by decide, by decide, by decide, progress, fun y path prog => ?_⟩
  show (4 : ℕ) < y 1
  exact needs_exit y path prog

/-- The inner section T blocks it too: its `V` is at address 3, which the owner must also have
passed before the victim can take its `P(S)`. This is the case a weaker reading drops. -/
private theorem inner_blockedAt : BlockedAt work .ordinary late2 lowRuns 2 0 1 1 := by
  refine ⟨by decide, by decide, by decide, by decide, progress, fun y path prog => ?_⟩
  show (3 : ℕ) < y 1
  exact Nat.lt_trans (by decide) (needs_exit y path prog)

private theorem outer_mem : 0 ∈ blockers work .ordinary 0 1 :=
  ⟨late2, lowRuns, 2, outer_blockedAt⟩

private theorem inner_mem : 1 ∈ blockers work .ordinary 0 1 :=
  ⟨late2, lowRuns, 2, inner_blockedAt⟩

/-- Blocking through each of the two semaphores. -/
example : BlockedThrough work .ordinary 0 1 false := ⟨0, outer_mem, rfl⟩
example : BlockedThrough work .ordinary 0 1 true := ⟨1, inner_mem, rfl⟩

/-- No section of the low job strictly contains the outer one. -/
private theorem no_outer_inside (l : Fin (work.code 1).count) :
    ¬ ((work.code 1).sec 0).Inside ((work.code 1).sec l) := by
  fin_cases l <;> decide

/-- **β*ᵢⱼ is exactly the outer section.** The inner one is in βᵢⱼ and is dropped only for
lying strictly inside a section that also blocks. -/
example : maximalBlockers work .ordinary 0 1 = {0} := by
  ext k
  fin_cases k
  · exact ⟨fun _ => rfl, fun _ => ⟨outer_mem, fun l _ => no_outer_inside l⟩⟩
  · refine ⟨fun h => absurd (show ((work.code 1).sec 1).Inside ((work.code 1).sec 0) by decide)
      (h.2 0 outer_mem), fun h => absurd h (by decide : (1 : Fin 2) ≠ 0)⟩

/-- β*ᵢ keeps the owner of each section. -/
example : (⟨1, 0⟩ : (j : Fin 2) × Fin (work.code j).count) ∈
    maximalBlockerUnion work .ordinary 0 :=
  ⟨outer_mem, fun l _ => no_outer_inside l⟩

/-- A job never blocks itself, and neither does one of equal or higher priority. -/
example : ∀ (a : Arrivals 2) (s : Schedule (Fin 2)) (t : ℕ) (k : Fin (work.code 1).count),
    ¬ BlockedAt work .ordinary a s t 1 1 k := fun _ _ _ _ h => absurd h.2.1 (by decide)

/-- Both sections of the nest block, so the inner one is dropped by maximality rather than by
never qualifying. -/
example : 1 ∈ blockers work .ordinary 0 1 ∧ 1 ∉ maximalBlockers work .ordinary 0 1 :=
  ⟨inner_mem, fun h => absurd (show ((work.code 1).sec 1).Inside ((work.code 1).sec 0) by decide)
    (h.2 0 outer_mem)⟩

/-- An owner of a blocking section is listed later and is strictly less urgent. -/
example : (0 : Fin 2) < 1 ∧ work.base 0 < work.base 1 := lower_of_mem_blockers outer_mem

end Cslib.Scheduling.RealTime.Semaphore.BlockingSetTests
