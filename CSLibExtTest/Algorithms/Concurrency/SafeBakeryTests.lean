/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Concurrency.SafeBakeryCorrectness

/-!
# Tests for Lamport's bakery algorithm over safe registers

* `N = 1`: process `0` reaches its critical section in thirteen steps (the request, the end of
  writing `choosing[0]`, the read of its own ticket, the write of its ticket `1`, the reset of
  `choosing[0]`, and L2/L3 for `j = 0`), so the three properties are about reachable critical
  sections.
* `N = 2`: the three properties instantiated, and mutual exclusion between processes `0` and `1`.
* A read overlapping a write: process `0` reads `number[1]` while process `1` writes its ticket
  `1`, and the read returns `42`; process `0` then holds `42` as its running maximum.
* A failure in the doorway: process `0` fails while reading tickets, recovers to its noncritical
  section with both registers zero, and can request again.
* `fcfs_needs_failure`: first come, first served fails without its failure case. Process `0`
  completes its doorway and fails; process `1` requests, reads the registers of process `0` as `0`
  while the failure resets them, and enters its critical section, which process `0` never does.
* Enabledness: process `0`, outside its noncritical section, can take a step.
-/

@[expose] public section

namespace Cslib.Algorithms.Concurrency.SafeBakery.Tests

open SafeBakeryState

/-- Process `0` of one reaches its critical section. -/
theorem exists_cs_one :
    ∃ s : SafeBakeryState 1, safeBakeryLTS.CanReach safeBakeryInit s ∧ s.pc 0 = .cs := by
  refine ⟨?s, ⟨[.request 0, .step 0, .step 0, .step 0, .step 0, .step 0, .step 0, .step 0,
    .step 0, .step 0, .step 0, .step 0, .step 0], ?run⟩, ?hcs⟩
  case run =>
    refine .stepL ⟨_, .request 0 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .raiseEnd 0 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .readStart 0 _ _ 0 rfl (Finset.mem_univ _), rfl⟩ ?_
    refine .stepL ⟨_, .readEnd 0 _ _ 0 _ _ 0 rfl (fun _ _ => rfl), rfl⟩ ?_
    refine .stepL ⟨_, .ticketStart 0 0 (by simp [SafeBakeryLabel.proc, loc]), rfl⟩ ?_
    refine .stepL ⟨_, .ticketEnd 0 1 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .lowerStart 0 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .lowerEnd 0 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .l2Start 0 0 (by decide) rfl, rfl⟩ ?_
    refine .stepL ⟨_, .l2Free 0 0 (by decide) _ _ rfl (fun _ _ => rfl), rfl⟩ ?_
    refine .stepL ⟨_, .l3Start 0 0 (by decide) rfl, rfl⟩ ?_
    refine .stepL ⟨_, .l3Pass 0 0 (by decide) _ _ 1 rfl (fun _ _ => rfl)
      (by unfold BakeryNProcesses.Before; decide), rfl⟩ ?_
    refine .stepL ⟨_, .enter 0 rfl, rfl⟩ ?_
    exact .refl
  case hcs => rfl

/-- With one process, the three properties instantiated. -/
example := safeBakery_correctness (N := 1)

/-- With two processes, the three properties instantiated. -/
example := safeBakery_correctness (N := 2)

/-- With two processes, processes `0` and `1` are never both in their critical sections. -/
example (s : SafeBakeryState 2) (hs : safeBakeryLTS.CanReach safeBakeryInit s) :
    ¬ (s.pc 0 = .cs ∧ s.pc 1 = .cs) := fun ⟨h0, h1⟩ =>
  absurd (safeBakery_mutualExclusion hs h0 h1) (by decide)

/-- A read overlapping a write: process `1` writes its ticket `1` while process `0` reads
`number[1]`, and the read returns `42`, which becomes the running maximum of process `0`. -/
theorem overlapping_read :
    ∃ s : SafeBakeryState 2, safeBakeryLTS.CanReach safeBakeryInit s ∧
      s.pc 0 = .doorway {0} 42 ∧ s.pc 1 = .writeTicket 1 ∧ s.number 1 = 0 := by
  refine ⟨?s, ⟨[.request 1, .step 1, .step 1, .step 1, .step 1, .step 1, .step 1, .request 0,
    .step 0, .step 0, .step 0], ?run⟩, ?h⟩
  case run =>
    refine .stepL ⟨_, .request 1 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .raiseEnd 1 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .readStart 1 _ _ 0 rfl (Finset.mem_univ _), rfl⟩ ?_
    refine .stepL ⟨_, .readEnd 1 _ _ 0 _ _ 0 rfl (fun _ _ => rfl), rfl⟩ ?_
    refine .stepL ⟨_, .readStart 1 _ _ 1 rfl (by decide), rfl⟩ ?_
    refine .stepL ⟨_, .readEnd 1 _ _ 1 _ _ 0 rfl (fun _ _ => rfl), rfl⟩ ?_
    refine .stepL ⟨_, .ticketStart 1 0 (by simp [SafeBakeryLabel.proc, loc]; decide), rfl⟩ ?_
    refine .stepL ⟨_, .request 0 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .raiseEnd 0 rfl, rfl⟩ ?_
    -- the read of `number[1]` starts while process `1` writes it
    refine .stepL ⟨_, .readStart 0 _ _ 1 rfl (Finset.mem_univ _), rfl⟩ ?_
    -- so it may return any value
    refine .stepL ⟨_, .readEnd 0 _ _ 1 _ _ 42 rfl (fun h _ => absurd h (by decide)), rfl⟩ ?_
    exact .refl
  case h => refine ⟨?_, rfl, rfl⟩; simp [SafeBakeryLabel.proc, loc]; decide

/-- A failure in the doorway: process `0` fails while reading tickets, recovers to its
noncritical section with both registers zero, and can then request again. -/
theorem failure_in_doorway :
    ∃ s : SafeBakeryState 2, safeBakeryLTS.CanReach safeBakeryInit s ∧
      s.pc 0 = .ncs ∧ s.choosing 0 = false ∧ s.number 0 = 0 ∧ s.choosingWrites 0 = 2 ∧
      safeBakeryLTS.ActionClassEnabled {ℓ | ℓ = .request 0} s := by
  refine ⟨?s, ⟨[.request 0, .step 0, .step 0, .fail 0, .step 0], ?run⟩, ?h⟩
  case run =>
    refine .stepL ⟨_, .request 0 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .raiseEnd 0 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .readStart 0 _ _ 1 rfl (Finset.mem_univ _), rfl⟩ ?_
    refine .stepL ⟨_, .fail 0, rfl⟩ ?_
    refine .stepL ⟨_, .recover 0 rfl, rfl⟩ ?_
    exact .refl
  case h => exact ⟨rfl, rfl, rfl, rfl, ⟨.request 0, rfl, _, _, .request 0 rfl, rfl⟩⟩

/-- First come, first served needs the failure case: process `0` completes its doorway while
process `1` is in its noncritical section, then fails, and process `1` enters its critical
section, reading the registers of process `0` while they are being reset. -/
theorem fcfs_needs_failure :
    ∃ s s' : SafeBakeryState 2, safeBakeryLTS.CanReach safeBakeryInit s ∧
      Waiting (s.pc 0) ∧ s.pc 1 = .ncs ∧ safeBakeryLTS.CanReach s s' ∧
      s'.pc 1 = .cs ∧ s'.pc 0 = .crashed := by
  refine ⟨?s, ?s', ⟨[.request 0, .step 0, .step 0, .step 0, .step 0, .step 0, .step 0, .step 0,
    .step 0, .step 0], ?run⟩, ?hw, ?h1, ⟨[.fail 0, .request 1, .step 1, .step 1, .step 1, .step 1,
    .step 1, .step 1, .step 1, .step 1, .step 1, .step 1, .step 1, .step 1, .step 1, .step 1,
    .step 1, .step 1, .step 1, .step 1], ?run'⟩, ?h2, ?h3⟩
  case run =>
    refine .stepL ⟨_, .request 0 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .raiseEnd 0 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .readStart 0 _ _ 0 rfl (Finset.mem_univ _), rfl⟩ ?_
    refine .stepL ⟨_, .readEnd 0 _ _ 0 _ _ 0 rfl (fun _ _ => rfl), rfl⟩ ?_
    refine .stepL ⟨_, .readStart 0 _ _ 1 rfl (by decide), rfl⟩ ?_
    refine .stepL ⟨_, .readEnd 0 _ _ 1 _ _ 0 rfl (fun _ _ => rfl), rfl⟩ ?_
    refine .stepL ⟨_, .ticketStart 0 0 (by simp [SafeBakeryLabel.proc, loc]; decide), rfl⟩ ?_
    refine .stepL ⟨_, .ticketEnd 0 1 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .lowerStart 0 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .lowerEnd 0 rfl, rfl⟩ ?_
    exact .refl
  case hw => trivial
  case run' =>
    refine .stepL ⟨_, .fail 0, rfl⟩ ?_
    refine .stepL ⟨_, .request 1 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .raiseEnd 1 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .readStart 1 _ _ 0 rfl (Finset.mem_univ _), rfl⟩ ?_
    refine .stepL ⟨_, .readEnd 1 _ _ 0 _ _ 0 rfl (fun h _ => absurd h (by decide)), rfl⟩ ?_
    refine .stepL ⟨_, .readStart 1 _ _ 1 rfl (by decide), rfl⟩ ?_
    refine .stepL ⟨_, .readEnd 1 _ _ 1 _ _ 0 rfl (fun _ _ => rfl), rfl⟩ ?_
    refine .stepL ⟨_, .ticketStart 1 0 (by simp [SafeBakeryLabel.proc, loc]; decide), rfl⟩ ?_
    refine .stepL ⟨_, .ticketEnd 1 1 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .lowerStart 1 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .lowerEnd 1 rfl, rfl⟩ ?_
    refine .stepL ⟨_, .l2Start 1 0 (by decide) rfl, rfl⟩ ?_
    refine .stepL ⟨_, .l2Free 1 0 (by decide) _ _ rfl (fun h _ => absurd h (by decide)), rfl⟩ ?_
    refine .stepL ⟨_, .l3Start 1 0 (by decide) rfl, rfl⟩ ?_
    refine .stepL ⟨_, .l3Pass 1 0 (by decide) _ _ 0 rfl (fun h _ => absurd h (by decide))
      (by simp), rfl⟩ ?_
    refine .stepL ⟨_, .l2Start 1 1 (by decide) rfl, rfl⟩ ?_
    refine .stepL ⟨_, .l2Free 1 1 (by decide) _ _ rfl (fun _ _ => rfl), rfl⟩ ?_
    refine .stepL ⟨_, .l3Start 1 1 (by decide) rfl, rfl⟩ ?_
    refine .stepL ⟨_, .l3Pass 1 1 (by decide) _ _ 1 rfl (fun _ _ => rfl)
      (by unfold BakeryNProcesses.Before; decide), rfl⟩ ?_
    refine .stepL ⟨_, .enter 1 rfl, rfl⟩ ?_
    exact .refl
  case h1 => rfl
  case h2 => rfl
  case h3 => rfl

/-- A process outside its noncritical section can take a step. -/
example (s : SafeBakeryState 2) (hs : safeBakeryLTS.CanReach safeBakeryInit s)
    (h : s.pc 0 = .crashed) : safeBakeryLTS.ActionClassEnabled {ℓ | ℓ = .step 0} s :=
  enabled_of_ne_ncs hs (by rw [h]; simp)

end Cslib.Algorithms.Concurrency.SafeBakery.Tests
