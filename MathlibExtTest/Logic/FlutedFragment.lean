/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Logic.FlutedFragment

namespace FlutedFragmentTest

open FlutedFormula

private inductive Symbol : ℕ → Type
  | flag : Symbol 0
  | unary : Symbol 1
  | same : Symbol 2
  | different : Symbol 2

private def interp : ∀ {k : ℕ}, Symbol k → (Fin k → Bool) → Prop
  | _, .flag, _ => True
  | _, .unary, w => w 0 = true
  | _, .same, w => w 0 = w 1
  | _, .different, w => w 0 ≠ w 1

private def unaryAtEnd : FlutedFormula Symbol false 3 := .atom .unary (by decide)

example : realize interp ![false, false, true] unaryAtEnd := rfl

example : ¬ realize interp ![true, true, false] unaryAtEnd :=
  fun h ↦ Bool.noConfusion h

private def unary : FlutedFormula Symbol false 1 := .atom .unary (by decide)
private def emptyAssignment (i : Fin 0) : Bool := i.elim0

example : realize interp emptyAssignment (.ex unary) := ⟨true, rfl⟩

example : ¬ realize interp emptyAssignment (.all unary) := fun h ↦ Bool.noConfusion (h false)

private def flag : FlutedFormula Symbol false 4 := .atom .flag (by decide)

example : realize interp ![false, false, false, false] flag := trivial

example : flag.UsesAtMost 0 := by unfold UsesAtMost; decide

private def lastEqual : FlutedFormula Symbol true 3 := .equal

example : realize interp ![false, true, true] lastEqual := rfl

example : ¬ realize interp ![false, false, true] lastEqual := fun h ↦ Bool.noConfusion h

example : ¬ lastEqual.UsesAtMost 1 := by unfold UsesAtMost; decide

example : RespectsTransitive interp {Symbol.same} := by
  intro r hr
  have he : r = Symbol.same := by simpa using hr
  subst r
  exact ⟨fun _ _ _ h₁ h₂ ↦ Eq.trans h₁ h₂⟩

example : ¬ RespectsTransitive interp {Symbol.different} := by
  intro h
  have h₁ : interp Symbol.different ![false, true] := by change false ≠ true; decide
  have h₂ : interp Symbol.different ![true, false] := by change true ≠ false; decide
  exact (h Symbol.different (by simp)).trans false true false h₁ h₂ rfl

end FlutedFragmentTest
