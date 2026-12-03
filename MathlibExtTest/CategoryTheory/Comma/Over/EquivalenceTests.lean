/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.Comma.Over.Equivalence
import MathlibExt.CategoryTheory.Comma.Over.Reflective

/-!
# Consumers of slice equivalences and reflection

The categories have independent object and morphism universes. The reflection consumer does
not assume that either category has limits.
-/

noncomputable section

open CategoryTheory

universe v₁ v₂ u₁ u₂

namespace MathlibExtTest.CategoryTheory.Comma.Over.EquivalenceTests

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

example (e : C ≌ D) (X : D) {Y Z W : Over (e.inverse.obj X)} (f : Y ⟶ Z) (g : Z ⟶ W) :
    ((e.over X).functor.map (f ≫ g)).left =
      e.functor.map f.left ≫ e.functor.map g.left := by
  simp

example (e : C ≌ D) (X : D) (Y : Over (e.inverse.obj X)) :
    ((e.over X).functor.obj Y).hom = e.functor.map Y.hom ≫ (e.counitIso.app X).hom := by
  simp

example (e : C ≌ D) (X : D) (Y : Over (e.inverse.obj X)) :
    (e.over X).unitIso.hom.app Y ≫ (e.over X).unitIso.inv.app Y = 𝟙 Y := by
  simp

example (e : C ≌ D) (X : D) (Y : Over X) :
    (e.over X).counitIso.inv.app Y ≫ (e.over X).counitIso.hom.app Y = 𝟙 Y := by
  simp

example (i : D ⥤ C) [Reflective i] (X : D) (Y : Over (i.obj X)) (Z : Over X) :
    ((reflector (Over.post (X := X) i)).obj Y ⟶ Z) ≃
      (Y ⟶ (Over.post i).obj Z) :=
  (reflectorAdjunction (Over.post (X := X) i)).homEquiv Y Z

example (i : D ⥤ C) [Reflective i] [Limits.PreservesFiniteLimits (reflector i)] (X : D) :
    Limits.PreservesFiniteLimits (reflector (Over.post (X := X) i)) := inferInstance

end MathlibExtTest.CategoryTheory.Comma.Over.EquivalenceTests
