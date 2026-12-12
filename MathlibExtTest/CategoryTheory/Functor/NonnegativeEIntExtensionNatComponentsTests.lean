/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Functor.NonnegativeEIntExtensionNatComponents
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Signed integer telescope through the completed-stage chart

Every natural stage is ℤ and each successor map is negation. The cocone to ℤ
has component x ↦ (-1)^n x at stage n. The native completion keeps its bottom
and negative stages zero and its top object ℤ.

The integer 3 enters each finite completed stage through the inverse canonical
chart. Its actual maps to top read 3, -3 and 3 at stages 0,1,2. The stage-one
value differs from zero and from the unsigned value.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

namespace MathlibExtTest.NonnegativeEIntNatComponents

private abbrev C := ModuleCat.{0} ℤ
private abbrev A : C := ModuleCat.of ℤ ℤ

private def signMap (n : ℕ) : A ⟶ A :=
  ModuleCat.ofHom
    { toFun := fun x => (-1 : ℤ) ^ n * x
      map_add' := fun x y => mul_add _ x y
      map_smul' := by
        intro c x
        change (-1 : ℤ) ^ n * (c * x) = c * ((-1 : ℤ) ^ n * x)
        ring }

private def diagram : ℕ ⥤ C :=
  Functor.ofSequence (X := fun _ => A) (fun _ => signMap 1)

private def toTop : diagram ⟶ (Functor.const ℕ).obj A :=
  NatTrans.ofSequence (fun n => signMap n) (by
    intro n
    change (Functor.ofSequence (X := fun _ => A) (fun _ => signMap 1)).map
        (homOfLE (Nat.le_add_right n 1)) ≫ signMap (n + 1) = signMap n ≫ 𝟙 A
    rw [Functor.ofSequence_map_homOfLE_succ]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (-1 : ℤ) ^ (n + 1) * ((-1 : ℤ) ^ 1 * x) = (-1 : ℤ) ^ n * x
    rw [pow_succ]
    ring)

private abbrev completed := Functor.nonnegativeEIntExtension diagram A toTop

private def input (n : ℕ) : completed.obj ((n : ℤ) : EInt) :=
  (Functor.nonnegativeIntObjIso diagram (n : ℤ) (by omega)).inv (3 : ℤ)

private theorem top_value (n : ℕ) :
    completed.map (homOfLE (show ((n : ℤ) : EInt) ≤ ⊤ by simp)) (input n) =
      (-1 : ℤ) ^ n * 3 := by
  have h := ConcreteCategory.congr_hom
    (Functor.nonnegativeEIntExtension_objIso_inv_comp_map_to_top_nat diagram A toTop n)
    (3 : ℤ)
  change completed.map (homOfLE (show ((n : ℤ) : EInt) ≤ ⊤ by simp)) (input n) =
    (-1 : ℤ) ^ n * 3 at h
  exact h

example : diagram.map (homOfLE (show 0 ≤ 1 by omega)) (3 : ℤ) = -3 := by
  have h := ConcreteCategory.congr_hom
    (Functor.ofSequence_map_homOfLE_succ (X := fun _ => A) (fun _ => signMap 1) 0)
    (3 : ℤ)
  simpa [diagram, signMap] using h

example : completed.map (homOfLE (show ((0 : ℤ) : EInt) ≤ ⊤ by simp)) (input 0) = 3 := by
  simpa using top_value 0

example : completed.map (homOfLE (show ((1 : ℤ) : EInt) ≤ ⊤ by simp)) (input 1) = -3 := by
  simpa using top_value 1

example : completed.map (homOfLE (show ((2 : ℤ) : EInt) ≤ ⊤ by simp)) (input 2) = 3 := by
  simpa using top_value 2

example : completed.map (homOfLE (show ((1 : ℤ) : EInt) ≤ ⊤ by simp)) (input 1) ≠ 0 ∧
    completed.map (homOfLE (show ((1 : ℤ) : EInt) ≤ ⊤ by simp)) (input 1) ≠ 3 := by
  rw [top_value]
  constructor <;> norm_num

example : IsZero (completed.obj ⊥) ∧ IsZero (completed.obj ((-1 : ℤ) : EInt)) := by
  constructor
  · change IsZero ((Functor.nonnegativeEIntExtension diagram A toTop).obj ⊥)
    rw [Functor.nonnegativeEIntExtension_obj_bot]
    exact isZero_zero C
  · change IsZero (Functor.nonnegativeIntObj diagram (-1))
    exact Functor.isZero_nonnegativeIntObj_of_neg diagram (-1) (by omega)

end MathlibExtTest.NonnegativeEIntNatComponents
