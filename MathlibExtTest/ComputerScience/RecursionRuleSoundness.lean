/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ComputerScience.RecursionRuleSoundness
import Mathlib.Data.Set.Insert

/-!
# Tests for soundness of Hoare logic with a recursive procedure

On states `ℕ` with auxiliary values `Unit`, each proof rule (atomic action, sequencing,
conditional, loop, consequence, assumption and recursion) derives a triple whose
precondition holds at the tested start state and whose postcondition is a nontrivial
property of the end state; soundness then yields both ordinary and depth-indexed
contextual validity, which are paired with concrete terminating executions. Successor sets
are singletons (`{s + 1}`, `{10}`, `{1}`), the guards `· = 0` and `· < 2` are neither always
true nor always false, and the recursion body calls the procedure on one branch.

Source: T. Nipkow, "Hoare logics for recursive procedures and unbounded nondeterminism",
CSL 2002, LNCS 2471, Sections 2–3.
-/

namespace MathlibExtTest.ComputerScience.RecursionRuleSoundness

open Cslib.RecursiveHoare

/-- Increment successor function used by most test commands. -/
private abbrev step : Nat → Set Nat := fun s => {s + 1}

/-- Constant successor function for the conditional's then-branch. -/
private abbrev toTen : Nat → Set Nat := fun _ => {10}

/-- Constant successor function for the recursion body's else-branch. -/
private abbrev toOne : Nat → Set Nat := fun _ => {1}

/-- Guard of the test conditional and the recursion body. -/
private abbrev isZero : Nat → Prop := fun s => s = 0

/-- The action rule derives its weakest-precondition triple. -/
private theorem deriv_action_step :
    Derivable (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
      ⟨fun _ s => ∀ t ∈ step s, t ≤ 1, .action step, fun _ s => s ≤ 1⟩ :=
  Derivable.action _ _ _

/-- From `0`, the increment action can only terminate in `1`. -/
private theorem deriv_step_01 :
    Derivable (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
      ⟨fun _ s => s = 0, .action step, fun _ s => s = 1⟩ := by
  apply Derivable.consequence (Derivable.action _ _ _)
  intro s t h z hz
  have hs : s = 0 := hz
  apply h z
  intro u hu
  change u ∈ ({s + 1} : Set Nat) at hu
  rw [Set.mem_singleton_iff] at hu
  omega

/-- From `1`, the increment action can only terminate in `2`. -/
private theorem deriv_step_12 :
    Derivable (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
      ⟨fun _ s => s = 1, .action step, fun _ s => s = 2⟩ := by
  apply Derivable.consequence (Derivable.action _ _ _)
  intro s t h z hz
  have hs : s = 1 := hz
  apply h z
  intro u hu
  change u ∈ ({s + 1} : Set Nat) at hu
  rw [Set.mem_singleton_iff] at hu
  omega

/-- Two increments take `0` to `2`, by the sequencing rule. -/
private theorem deriv_seq_step :
    Derivable (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
      ⟨fun _ s => s = 0, .seq (.action step) (.action step), fun _ s => s = 2⟩ :=
  Derivable.seq deriv_step_01 deriv_step_12

/-- The conditional takes states at most `1` to states at most `10`, by the conditional rule. -/
private theorem deriv_ite_zero :
    Derivable (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
      ⟨fun _ s => s ≤ 1, .ite isZero (.action toTen) (.action step),
       fun _ s => s ≤ 10⟩ := by
  apply Derivable.ite
  · apply Derivable.consequence (Derivable.action _ _ _)
    intro s t h z hz
    apply h z
    intro u hu
    change u ∈ ({10} : Set Nat) at hu
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact le_refl 10
  · apply Derivable.consequence (Derivable.action _ _ _)
    intro s t h z hz
    have hs : s ≤ 1 := hz.1
    apply h z
    intro u hu
    change u ∈ ({s + 1} : Set Nat) at hu
    rw [Set.mem_singleton_iff] at hu
    omega

/-- The loop preserves `· ≤ 2` and exits with a false guard, by the while rule. -/
private theorem deriv_loop_two :
    Derivable (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
      ⟨fun _ s => s ≤ 2, .while (fun s => s < 2) (.action step),
       fun _ s => s ≤ 2 ∧ ¬ s < 2⟩ := by
  apply Derivable.while
  apply Derivable.consequence (Derivable.action _ _ _)
  intro s t h z hz
  have hs : s < 2 := hz.2
  apply h z
  intro u hu
  change u ∈ ({s + 1} : Set Nat) at hu
  rw [Set.mem_singleton_iff] at hu
  omega

/-- Weakening the postcondition of the `0 → 1` step, by the consequence rule. -/
private theorem deriv_weaken_post :
    Derivable (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
      ⟨fun _ s => s = 0, .action step, fun _ s => s ≤ 1⟩ := by
  apply Derivable.consequence deriv_step_01
  intro s t h z hz
  have ht : t = 1 := h z hz
  omega

/-- The assumption rule derives the assumed call triple. -/
private theorem deriv_assumption :
    Derivable (.action step : Cmd Nat)
      ({⟨fun _ s => s = 0, .call, fun _ s => s = 1⟩} : Set (Triple Unit Nat))
      ⟨fun _ s => s = 0, .call, fun _ s => s = 1⟩ :=
  Derivable.assumption

/-- The recursion rule derives the call triple for a body that calls itself when the
guard holds and otherwise steps to `1`. -/
private theorem deriv_recursion :
    Derivable (.ite isZero .call (.action toOne) : Cmd Nat) (∅ : Set (Triple Unit Nat))
      ⟨fun _ s => s ≤ 1, .call, fun _ s => s ≤ 1⟩ := by
  apply Derivable.recursion
  apply Derivable.ite
  · apply Derivable.consequence Derivable.assumption
    intro s t h z hz
    exact h z hz.1
  · apply Derivable.consequence (Derivable.action _ _ _)
    intro s t h z hz
    apply h z
    intro u hu
    change u ∈ ({1} : Set Nat) at hu
    rw [Set.mem_singleton_iff] at hu
    subst hu
    exact le_refl 1

/-- Soundness for the action triple, ordinarily and at depth `0`. -/
private theorem action_sound :
    ContextValid (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => ∀ t ∈ step s, t ≤ 1, .action step, fun _ s => s ≤ 1⟩ ∧
      ContextValidAt (.call : Cmd Nat) 0 (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => ∀ t ∈ step s, t ≤ 1, .action step, fun _ s => s ≤ 1⟩ :=
  have h := derivable_contextualSoundness _ _ _ _ _ deriv_action_step
  ⟨h.2, h.1 0⟩

/-- The increment action runs from `0` to `1`. -/
private theorem exec_step_01 : Exec (.call : Cmd Nat) (.action step) 0 1 :=
  Exec.action rfl

/-- End-to-end: the `0 → 1` execution together with soundness of the action triple. -/
private theorem action_closed :
    Exec (.call : Cmd Nat) (.action step) 0 1 ∧
      ContextValid (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => ∀ t ∈ step s, t ≤ 1, .action step, fun _ s => s ≤ 1⟩ :=
  ⟨exec_step_01, action_sound.1⟩

/-- Soundness for the sequencing triple, ordinarily and at depth `0`. -/
private theorem seq_sound :
    ContextValid (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s = 0, .seq (.action step) (.action step), fun _ s => s = 2⟩ ∧
      ContextValidAt (.call : Cmd Nat) 0 (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s = 0, .seq (.action step) (.action step), fun _ s => s = 2⟩ :=
  have h := derivable_contextualSoundness _ _ _ _ _ deriv_seq_step
  ⟨h.2, h.1 0⟩

/-- Two increments run from `0` to `2`. -/
private theorem exec_seq_02 :
    Exec (.call : Cmd Nat) (.seq (.action step) (.action step)) 0 2 :=
  Exec.seq (t := 1) (Exec.action rfl) (Exec.action rfl)

/-- End-to-end: the `0 → 2` sequencing execution together with soundness of its triple. -/
private theorem seq_closed :
    Exec (.call : Cmd Nat) (.seq (.action step) (.action step)) 0 2 ∧
      ContextValid (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s = 0, .seq (.action step) (.action step), fun _ s => s = 2⟩ :=
  ⟨exec_seq_02, seq_sound.1⟩

/-- Soundness for the conditional triple, ordinarily and at depth `0`. -/
private theorem ite_sound :
    ContextValid (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s ≤ 1, .ite isZero (.action toTen) (.action step),
         fun _ s => s ≤ 10⟩ ∧
      ContextValidAt (.call : Cmd Nat) 0 (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s ≤ 1, .ite isZero (.action toTen) (.action step),
         fun _ s => s ≤ 10⟩ :=
  have h := derivable_contextualSoundness _ _ _ _ _ deriv_ite_zero
  ⟨h.2, h.1 0⟩

/-- From `0`, the conditional takes the then-branch to `10`. -/
private theorem exec_ite_then :
    Exec (.call : Cmd Nat) (.ite isZero (.action toTen) (.action step)) 0 10 :=
  Exec.iteTrue rfl (Exec.action rfl)

/-- End-to-end: the then-branch execution together with soundness of the conditional. -/
private theorem ite_then_closed :
    Exec (.call : Cmd Nat) (.ite isZero (.action toTen) (.action step)) 0 10 ∧
      ContextValid (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s ≤ 1, .ite isZero (.action toTen) (.action step),
         fun _ s => s ≤ 10⟩ :=
  ⟨exec_ite_then, ite_sound.1⟩

/-- From `1`, the conditional takes the else-branch to `2`. -/
private theorem exec_ite_else :
    Exec (.call : Cmd Nat) (.ite isZero (.action toTen) (.action step)) 1 2 :=
  Exec.iteFalse (by decide) (Exec.action rfl)

/-- End-to-end: the else-branch execution together with soundness of the conditional. -/
private theorem ite_else_closed :
    Exec (.call : Cmd Nat) (.ite isZero (.action toTen) (.action step)) 1 2 ∧
      ContextValid (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s ≤ 1, .ite isZero (.action toTen) (.action step),
         fun _ s => s ≤ 10⟩ :=
  ⟨exec_ite_else, ite_sound.1⟩

/-- Soundness for the loop triple, ordinarily and at depth `0`. -/
private theorem loop_sound :
    ContextValid (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s ≤ 2, .while (fun s => s < 2) (.action step),
         fun _ s => s ≤ 2 ∧ ¬ s < 2⟩ ∧
      ContextValidAt (.call : Cmd Nat) 0 (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s ≤ 2, .while (fun s => s < 2) (.action step),
         fun _ s => s ≤ 2 ∧ ¬ s < 2⟩ :=
  have h := derivable_contextualSoundness _ _ _ _ _ deriv_loop_two
  ⟨h.2, h.1 0⟩

/-- From `0`, the loop iterates twice and stops at `2`. -/
private theorem exec_loop_run :
    Exec (.call : Cmd Nat) (.while (fun s => s < 2) (.action step)) 0 2 :=
  Exec.whileTrue (t := 1) (r := 2) (by decide) (Exec.action rfl)
    (Exec.whileTrue (t := 2) (r := 2) (by decide) (Exec.action rfl)
      (Exec.whileFalse (by decide)))

/-- End-to-end: the two-iteration execution together with soundness of the loop triple. -/
private theorem loop_run_closed :
    Exec (.call : Cmd Nat) (.while (fun s => s < 2) (.action step)) 0 2 ∧
      ContextValid (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s ≤ 2, .while (fun s => s < 2) (.action step),
         fun _ s => s ≤ 2 ∧ ¬ s < 2⟩ :=
  ⟨exec_loop_run, loop_sound.1⟩

/-- From `2`, the loop exits at once. -/
private theorem exec_loop_exit :
    Exec (.call : Cmd Nat) (.while (fun s => s < 2) (.action step)) 2 2 :=
  Exec.whileFalse (by decide)

/-- End-to-end: the immediate-exit execution together with soundness of the loop triple. -/
private theorem loop_exit_closed :
    Exec (.call : Cmd Nat) (.while (fun s => s < 2) (.action step)) 2 2 ∧
      ContextValidAt (.call : Cmd Nat) 0 (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s ≤ 2, .while (fun s => s < 2) (.action step),
         fun _ s => s ≤ 2 ∧ ¬ s < 2⟩ :=
  ⟨exec_loop_exit, loop_sound.2⟩

/-- Soundness for the consequence triple, ordinarily and at depth `0`. -/
private theorem weaken_sound :
    ContextValid (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s = 0, .action step, fun _ s => s ≤ 1⟩ ∧
      ContextValidAt (.call : Cmd Nat) 0 (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s = 0, .action step, fun _ s => s ≤ 1⟩ :=
  have h := derivable_contextualSoundness _ _ _ _ _ deriv_weaken_post
  ⟨h.2, h.1 0⟩

/-- End-to-end: the `0 → 1` execution together with soundness of the weakened triple. -/
private theorem weaken_closed :
    Exec (.call : Cmd Nat) (.action step) 0 1 ∧
      ContextValid (.call : Cmd Nat) (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s = 0, .action step, fun _ s => s ≤ 1⟩ :=
  ⟨exec_step_01, weaken_sound.1⟩

/-- Soundness for the assumption triple in its singleton context, ordinarily and at
depth `2`. -/
private theorem assumption_sound :
    ContextValid (.action step : Cmd Nat)
        ({⟨fun _ s => s = 0, .call, fun _ s => s = 1⟩} : Set (Triple Unit Nat))
        ⟨fun _ s => s = 0, .call, fun _ s => s = 1⟩ ∧
      ContextValidAt (.action step : Cmd Nat) 2
        ({⟨fun _ s => s = 0, .call, fun _ s => s = 1⟩} : Set (Triple Unit Nat))
        ⟨fun _ s => s = 0, .call, fun _ s => s = 1⟩ :=
  have h := derivable_contextualSoundness _ _ _ _ _ deriv_assumption
  ⟨h.2, h.1 2⟩

/-- Soundness for the recursion triple, ordinarily and at depth `2`. -/
private theorem recursion_sound :
    ContextValid (.ite isZero .call (.action toOne) : Cmd Nat) (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s ≤ 1, .call, fun _ s => s ≤ 1⟩ ∧
      ContextValidAt (.ite isZero .call (.action toOne) : Cmd Nat) 2
        (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s ≤ 1, .call, fun _ s => s ≤ 1⟩ :=
  have h := derivable_contextualSoundness _ _ _ _ _ deriv_recursion
  ⟨h.2, h.1 2⟩

/-- From `1`, the call runs the else-branch and terminates in `1`. -/
private theorem exec_rec_call :
    Exec (.ite isZero .call (.action toOne) : Cmd Nat) .call 1 1 :=
  Exec.call (Exec.iteFalse (by decide) (Exec.action rfl))

/-- From `1`, the call runs at depth `2` and terminates in `1`. -/
private theorem exec_rec_call_at :
    ExecAt (.ite isZero .call (.action toOne) : Cmd Nat) 2 .call 1 1 :=
  ExecAt.call (n := 1) (ExecAt.iteFalse (by decide) (ExecAt.action rfl))

/-- End-to-end: the terminating call together with soundness of the recursion triple. -/
private theorem recursion_closed :
    Exec (.ite isZero .call (.action toOne) : Cmd Nat) .call 1 1 ∧
      ContextValid (.ite isZero .call (.action toOne) : Cmd Nat) (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s ≤ 1, .call, fun _ s => s ≤ 1⟩ :=
  ⟨exec_rec_call, recursion_sound.1⟩

/-- End-to-end: the depth-`2` call together with depth-`2` soundness of the recursion
triple. -/
private theorem recursion_closed_at :
    ExecAt (.ite isZero .call (.action toOne) : Cmd Nat) 2 .call 1 1 ∧
      ContextValidAt (.ite isZero .call (.action toOne) : Cmd Nat) 2
        (∅ : Set (Triple Unit Nat))
        ⟨fun _ s => s ≤ 1, .call, fun _ s => s ≤ 1⟩ :=
  ⟨exec_rec_call_at, recursion_sound.2⟩

end MathlibExtTest.ComputerScience.RecursionRuleSoundness
