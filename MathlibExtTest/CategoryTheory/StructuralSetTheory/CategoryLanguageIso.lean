/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.StructuralSetTheory.CategoryLanguageIso
import Mathlib.CategoryTheory.Limits.Types.Products
import Batteries.Tactic.Lint

/-! Truth preservation under a nonidentity isomorphism of concrete context assignments. -/

open CategoryTheory CategoryTheory.StructuralSetTheory.CategoryLanguage

namespace CategoryLanguageIsoTests

private abbrev loopContext : Context := ⟨1, 1, fun _ => 0, fun _ => 0⟩

private def trueAssignment : Assignment loopContext (Type 0) where
  obj _ := Bool
  hom _ := ↾fun _ => true

private def falseAssignment : Assignment loopContext (Type 0) where
  obj _ := Bool
  hom _ := ↾fun _ => false

private def swap : Bool ≅ Bool where
  hom := ↾Bool.not
  inv := ↾Bool.not
  hom_inv_id := by ext b; cases b <;> rfl
  inv_hom_id := by ext b; cases b <;> rfl

private def swapAssignmentIso : AssignmentIso trueAssignment falseAssignment where
  objIso _ := swap
  comm _ := by ext b; cases b <;> rfl

-- The arrow interpretations differ, but negation conjugates them and preserves every formula.
example (φ : Formula loopContext) : φ.Realize trueAssignment ↔ φ.Realize falseAssignment :=
  φ.realize_iff_of_iso swapAssignmentIso

-- Reversing the same compatibility squares gives the converse transport.
example (φ : Formula loopContext) : φ.Realize falseAssignment ↔ φ.Realize trueAssignment :=
  φ.realize_iff_of_iso swapAssignmentIso.symm

private abbrev bareContext : Context := ⟨1, 0, Fin.elim0, Fin.elim0⟩

private def bareBool : Assignment bareContext (Type 0) where
  obj _ := Bool
  hom := Fin.elim0

private def bareSwap : AssignmentIso bareBool bareBool where
  objIso _ := swap
  comm i := Fin.elim0 i

-- Even identical assignments need not have a unique compatible isomorphism.
-- Replacement of contexts must require uniqueness of the whole isomorphism tuple.
example : AssignmentIso.refl bareBool ≠ bareSwap := by
  intro h
  have hh := congrArg (fun e : AssignmentIso bareBool bareBool => (e.objIso 0).hom false) h
  change false = true at hh
  cases hh

-- In contrast, there is only one compatible isomorphism of empty contexts.
example {C : Type*} [Category C] {a b : Assignment Context.empty C}
    (e f : AssignmentIso a b) : e = f := by
  apply AssignmentIso.ext
  intro X
  exact Fin.elim0 X

-- Each constant arrow is idempotent; this is a concrete atom involving a composite term.
example : (Formula.equal (.comp (.var 0) (.var 0)) (.var 0)).Realize trueAssignment := by
  change ((↾fun _ : Bool => true) : Bool ⟶ Bool) ≫ (↾fun _ => true) = (↾fun _ => true)
  ext b
  rfl

example : (Formula.equal (.comp (.var 0) (.var 0)) (.var 0)).Realize falseAssignment := by
  apply (Formula.realize_iff_of_iso _ swapAssignmentIso).mp
  change ((↾fun _ : Bool => true) : Bool ⟶ Bool) ≫ (↾fun _ => true) = (↾fun _ => true)
  ext b
  rfl

end CategoryLanguageIsoTests

#print axioms CategoryTheory.StructuralSetTheory.CategoryLanguage.AssignmentIso.realize_comm
#print axioms CategoryTheory.StructuralSetTheory.CategoryLanguage.AssignmentIso.symm
#print axioms CategoryTheory.StructuralSetTheory.CategoryLanguage.AssignmentIso.trans
#print axioms CategoryTheory.StructuralSetTheory.CategoryLanguage.Formula.realize_iff_of_iso

#lint only unusedArguments in MathlibExt.CategoryTheory.StructuralSetTheory.CategoryLanguageIso
