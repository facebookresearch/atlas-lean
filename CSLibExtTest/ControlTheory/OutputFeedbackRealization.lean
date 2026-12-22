/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.OutputFeedbackRealization

open ControlTheory

private def blink : Nat → Bool
  | 0 => false
  | n + 1 => !(blink n)

private def blind (_ : Bool) : Unit := ()
private def allowAll (_ : Nat) (_ _ : Bool) : Prop := True
private def toggle : Cslib.FLTS Bool Bool := ⟨fun x u => if u then !x else x⟩
private def copyInput : Cslib.FLTS Bool Bool := ⟨fun _ u => u⟩

-- A constant observation can hide distinct successors: the same input toggles either state.
example : blink = trajectory (autonomous (fun x => toggle.tr x true)) false (fun _ => ()) := by
  have each (n : Nat) : OutputStepEligible toggle blink allowAll n true := ⟨rfl, trivial⟩
  exact ((outputFeedback_realizes_iff toggle blind (fun _ => true) false blink allowAll).mpr
    ⟨rfl, each⟩).1

-- One step is compatible, but two visits with the same observation require opposite inputs.
example : (∃ action : Unit → Bool,
      ∀ n < 1, OutputStepEligible copyInput blink allowAll n (action (blind (blink n)))) ∧
    ¬ ∃ action : Unit → Bool,
      ∀ n, OutputStepEligible copyInput blink allowAll n (action (blind (blink n))) := by
  constructor
  · refine ⟨fun _ => true, fun n hn => ?_⟩
    have zero : n = 0 := by omega
    subst n
    exact ⟨rfl, trivial⟩
  · intro whole
    have prefixes := (exists_outputFeedback_iff_forall_prefix copyInput blind blink allowAll).mp whole
    obtain ⟨action, works⟩ := prefixes 2
    have one : action () = true := (works 0 (by decide)).1
    have two : action () = false := (works 1 (by decide)).1
    exact Bool.noConfusion (one.symm.trans two)

private def remain : Cslib.FLTS Unit Nat := ⟨fun _ _ => ()⟩
private def onlyOutput (_ : Unit) : Unit := ()
private def atLeast (n : Nat) (_ : Unit) (u : Nat) : Prop := n ≤ u

-- Infinite inputs can satisfy every finite prefix without one common permitted input.
example : (∀ k : Nat, ∃ action : Unit → Nat,
      ∀ n < k, OutputStepEligible remain (fun _ => ()) atLeast n (action (onlyOutput ()))) ∧
    ¬ ∃ action : Unit → Nat,
      ∀ n, OutputStepEligible remain (fun _ => ()) atLeast n (action (onlyOutput ())) := by
  constructor
  · exact fun k => ⟨fun _ => k, fun _ hn => ⟨rfl, Nat.le_of_lt hn⟩⟩
  · rintro ⟨action, works⟩
    exact Nat.not_succ_le_self (action ()) (works (action () + 1)).2
