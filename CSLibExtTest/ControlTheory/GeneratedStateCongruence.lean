/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ControlTheory.GeneratedStateCongruence

namespace ControlTheory

private def full : Cslib.FLTS (Bool × Bool) Unit := ⟨fun x _ ↦ (!x.1, !x.2)⟩
private def visible : Cslib.FLTS Bool Unit := ⟨fun x _ ↦ !x⟩
private def seedEq (x y : Bool × Bool) : Prop := x = (false, false) ∧ y = (false, true)

-- One common input propagates the seed equation into the other visible layer.
example : generatedStateClass full seedEq (true, true) =
    generatedStateClass full seedEq (true, false) := by
  apply (generatedStateClass_eq_iff full seedEq _ _).mpr
  have h : seedEq (false, false) (false, true) := ⟨rfl, rfl⟩
  exact generatedStateSetoid_step full seedEq () (generatedStateSetoid_contains full seedEq h)

-- The quotient still distinguishes the visible components: projection descends.
example : generatedStateClass full seedEq (false, false) ≠
    generatedStateClass full seedEq (true, true) := by
  have identifies (x y : Bool × Bool) (h : seedEq x y) : x.1 = y.1 := by
    rcases h with ⟨rfl, rfl⟩
    rfl
  obtain ⟨d, fac, _, _⟩ := existsUnique_generatedStateFactor full visible seedEq Prod.fst
    identifies (fun _ _ ↦ rfl)
  intro eq
  have e := congrArg d eq
  rw [fac, fac] at e
  change false = true at e
  cases e

end ControlTheory
