/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.DfaLastDepartureDrainTest
public meta import CSLibExt.Computability.Automata.DfaLastDepartureDrainTest

import Mathlib.Tactic

open DrainTest
private def M : DFA Unit Bool := ⟨fun s _ => s,false,∅⟩
example : Drains M false (push (fun _ => []) false ()) false := Drains.step _ _ .done
private def stranded (q : Bool) : List Unit := if q then [()] else []
example : ¬Drains M false stranded false := by
  intro drain; obtain ⟨_,rank,h⟩ := (criterion M stranded false false).1 drain
  have impossible := h true () (by rfl) (by decide); simp [M] at impossible
