/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.PromisedAdviceConflictColoring
public meta import MathlibExt.Complexity.PromisedAdviceConflictColoring

open PromiseAdvice
private def partialRow (u x : Bool) : Option Bool := if x then some u else none
example : ¬Fits partialRow 1 := by
  rintro ⟨c,d,h⟩; have a := h false true false rfl; have b := h true true true rfl
  have e := Subsingleton.elim (c false) (c true); grind
example : Fits (fun _ _ : Bool => (none : Option Bool)) 1 := ⟨fun _ => 0,fun _ _ => false,by simp⟩
