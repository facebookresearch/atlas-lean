/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.DfaSingleEntrySilentRedirections
public meta import CSLibExt.Computability.Automata.DfaSingleEntrySilentRedirections

open SilentRow
private def machine : DFA Unit Bool := ⟨fun q _ => !q,false,{true}⟩
example : (edit machine false () false).accepts ≠ machine.accepts := by
  intro h; have e := Set.ext_iff.mp h [()]; simp [edit,machine,DFA.accepts,DFA.acceptsFrom] at e

private def frozen : DFA Unit Bool := ⟨fun q _ => q,false,{true}⟩
private theorem frozenAt (q : Bool) (w : List Unit) : frozen.evalFrom q w=q := by
  induction w with | nil => rfl | cons a w ih => exact ih

example : (edit frozen true () false).accepts=frozen.accepts := by
  apply ((classify frozen true ()).1 false).2
  rintro ⟨w,h⟩; change frozen.evalFrom false w=true at h; rw [frozenAt] at h; contradiction
