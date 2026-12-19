/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.TwoLetterReversibleProbeOrientations
public meta import CSLibExt.Computability.Automata.TwoLetterReversibleProbeOrientations

import Mathlib.Tactic

open RevOrient
example : Match (true,false) (false,true) (false,true) (true,false) := Or.inr ⟨rfl,rfl⟩
example : ¬Match (true,true) (false,false) (false,true) (true,false) := by unfold Match; decide

private def opposite : Equiv.Perm (Bool × Bool) :=
  ⟨fun (i,s) => (i,!s),fun (i,s) => (i,!s),by intro z; simp,by intro z; simp⟩
private def mixed (b : Bool) (s : Bool × Bool) := if b=s.1 then s else opposite s
example : Fits (Equiv.refl _) opposite (fun _ _ => False) mixed := by
  refine ⟨?_,?_,by simp⟩
  · intro b; have inv (i : Bool × Bool) : mixed b (mixed b i)=i := by
              obtain ⟨c,s⟩ := i; cases b <;> cases c <;> cases s <;> rfl
    exact ⟨Function.LeftInverse.injective inv,Function.RightInverse.surjective inv⟩
  · rintro ⟨c,s⟩; cases c <;> cases s <;> unfold Match <;> decide
example : ¬Fits (Equiv.refl _) opposite (fun _ _ => True) mixed := by
  intro h; have e := h.2.2 (false,false) (true,false) trivial
  rcases e with ⟨l,_⟩|⟨l,_⟩ <;> contradiction
