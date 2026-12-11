/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.IC3FrameInvariants

/-!
# Tests for frame invariants of IC3

These finite-state examples apply `Cslib.LTS.ic3_frameInvariants_preservation_convergence`
to both counterexample checks, strengthening and propagation that remove states, adding a frame,
and convergence with a reachable noninitial state. The rule and convergence corollaries
take the frame and rule predicates as hypotheses, since their definitions are opaque on import.

## Main results

`CSLibExtTest.ComputerScience.IC3FrameInvariants.initial_counterexample` checks the
length-zero branch; the remaining examples derive rule and convergence corollaries.

Source: A. R. Bradley, *SAT-based model checking without unrolling*, VMCAI 2011, LNCS 6538,
Springer, 2011, §4 and §6 (Listing 1.1, assertion A), for finite propositional transition
systems whose rules add clauses and which test clause-set equality of adjacent frames; the
statement here allows any set of states `c` and equality of frames as sets.
-/

public section

namespace CSLibExtTest.ComputerScience.IC3FrameInvariants

private abbrev system : Cslib.LTS (Fin 4) Unit where
  Tr s _ t := (s.val = 0 ∧ t.val = 1) ∨ (s.val = 1 ∧ t.val = 1) ∨
    (s.val = 2 ∧ t.val = 3)

private abbrev initial : Set (Fin 4) := {s | s.val = 0}

private abbrev safe : Set (Fin 4) := {s | s.val ≤ 2}

private abbrev core : Set (Fin 4) := {s | s.val ≤ 1}

private abbrev frames (j : ℕ) : Set (Fin 4) :=
  if j = 0 then initial else if j < 3 then core else safe

private abbrev strengthened (j : ℕ) : Set (Fin 4) :=
  if j = 0 then initial else if j ≤ 3 then core else safe

private abbrev wide (j : ℕ) : Set (Fin 4) :=
  if j = 0 then initial else if j = 1 then safe else Set.univ

private abbrev propagated (j : ℕ) : Set (Fin 4) :=
  if j = 1 then core else wide j

private abbrev extended (j : ℕ) : Set (Fin 4) :=
  if j = 3 then safe else frames j

private theorem rules (k : ℕ) (F : ℕ → Set (Fin 4))
    (hF : system.ic3FramesInv initial safe k F) :
    (∀ F', system.ic3Strengthen initial safe k F F' →
      system.ic3FramesInv initial safe k F') ∧
    (∀ F', system.ic3Propagate k F F' → system.ic3FramesInv initial safe k F') ∧
    (∀ F', system.ic3NewFrame safe k F F' → system.ic3FramesInv initial safe (k + 1) F') ∧
    (∀ i, i < k → F i = F (i + 1) →
      system.InductiveFrom initial (F i) ∧ F i ⊆ safe ∧ system.reachableFrom initial ⊆ safe) := by
  have h := system.ic3_frameInvariants_preservation_convergence initial safe k F
  have hchecks := (h.resolve_left (by decide)).resolve_left (by decide)
  exact hchecks.2.2 hF

/-- `CSLibExtTest.ComputerScience.IC3FrameInvariants.initial_counterexample` exercises
the length-zero branch with a terminal unsafe initial state. -/
public theorem initial_counterexample : ∃ s : Fin 4, s.val = 3 ∧ ¬s.val ≤ 2 := by
  have h := system.ic3_frameInvariants_preservation_convergence
    {s | s.val = 3} safe 3 frames
  rcases h with h | h | h
  · exact h
  · exact False.elim ((by decide : ¬ ∃ s a t,
      s ∈ ({s : Fin 4 | s.val = 3} : Set (Fin 4)) ∧ system.Tr s a t ∧ t ∉ safe) h)
  · exact False.elim ((by
      change ¬ ∀ s : Fin 4, s.val = 3 → s.val ≤ 2
      decide : ¬ ({s : Fin 4 | s.val = 3} : Set (Fin 4)) ⊆ safe) h.1)

example : ∃ s a t, s ∈ ({s : Fin 4 | s.val = 2} : Set (Fin 4)) ∧
    system.Tr s a t ∧ t ∉ safe := by
  have h := system.ic3_frameInvariants_preservation_convergence
    {s | s.val = 2} safe 3 frames
  rcases h with h | h | h
  · exact False.elim ((by decide : ¬ ∃ s,
      s ∈ ({s : Fin 4 | s.val = 2} : Set (Fin 4)) ∧ s ∉ safe) h)
  · exact h
  · exact False.elim ((by decide : ¬ ∀ s a t,
      s ∈ ({s : Fin 4 | s.val = 2} : Set (Fin 4)) → system.Tr s a t → t ∈ safe) h.2.1)

example (hF : system.ic3FramesInv initial safe 3 frames)
    (hstrengthen : system.ic3Strengthen initial safe 3 frames strengthened) :
    system.ic3FramesInv initial safe 3 strengthened ∧
    (2 : Fin 4) ∈ frames 3 ∧ (2 : Fin 4) ∉ strengthened 3 ∧
    system.reachableFrom initial ⊆ safe := by
  have hnew := (rules 3 frames hF).1 strengthened hstrengthen
  have hconverged := (rules 3 strengthened hnew).2.2.2 1 (by decide) rfl
  exact ⟨hnew, by simp [frames, safe], by simp [strengthened, core], hconverged.2.2⟩

example (hF : system.ic3FramesInv initial safe 2 wide)
    (hpropagate : system.ic3Propagate 2 wide propagated) :
    system.ic3FramesInv initial safe 2 propagated ∧
    (2 : Fin 4) ∈ wide 1 ∧ (2 : Fin 4) ∉ propagated 1 ∧
    (3 : Fin 4) ∈ propagated 2 := by
  exact ⟨(rules 2 wide hF).2.1 propagated hpropagate, by simp [wide, safe],
    by simp [propagated, core], by simp [propagated, wide]⟩

example (hF : system.ic3FramesInv initial safe 2 frames)
    (hnewFrame : system.ic3NewFrame safe 2 frames extended) :
    system.ic3FramesInv initial safe 3 extended ∧
    (2 : Fin 4) ∉ frames 2 ∧ (2 : Fin 4) ∈ extended 3 ∧
    system.InductiveFrom initial (extended 1) ∧ system.reachableFrom initial ⊆ safe := by
  have hnew := (rules 2 frames hF).2.2.1 extended hnewFrame
  have hconverged := (rules 3 extended hnew).2.2.2 1 (by decide) rfl
  exact ⟨hnew, by simp [frames, core], by simp [extended, safe],
    hconverged.1, hconverged.2.2⟩

example (hF : system.ic3FramesInv initial safe 3 frames) :
    system.InductiveFrom initial (frames 1) ∧ frames 1 ⊆ safe ∧
    system.reachableFrom initial ⊆ safe ∧
    (1 : Fin 4) ∈ system.reachableFrom initial ∧ (1 : Fin 4) ∉ initial := by
  have h := (rules 3 frames hF).2.2.2 1 (by decide) rfl
  refine ⟨h.1, h.2.1, h.2.2, ?_, by decide⟩
  exact ⟨0, by decide, [()], Cslib.LTS.MTr.single system (by decide)⟩

end CSLibExtTest.ComputerScience.IC3FrameInvariants
