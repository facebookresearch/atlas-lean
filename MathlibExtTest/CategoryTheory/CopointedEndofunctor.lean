/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.CopointedEndofunctor
import Mathlib.CategoryTheory.Types.Basic

open CategoryTheory

namespace CopointedEndofunctorTests

universe u

private def unitTaggedFunctor : Type u ⥤ Type u where
  obj X := X × PUnit.{1}
  map f := ↾fun x ↦ (f x.1, x.2)
  map_id X := by apply ConcreteCategory.hom_ext; intro x; rfl
  map_comp f g := by apply ConcreteCategory.hom_ext; intro x; rfl

private def unitTagged : InvertiblyCopointedEndofunctor (Type u) where
  toFunctor := unitTaggedFunctor
  counitIso := NatIso.ofComponents (fun X ↦
    { hom := ↾Prod.fst
      inv := ↾fun x ↦ (x, PUnit.unit)
      hom_inv_id := by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, ⟨⟩⟩
        rfl
      inv_hom_id := by apply ConcreteCategory.hom_ext; intro x; rfl }) (by intro X Y f; apply ConcreteCategory.hom_ext; intro x; rfl)

private def increment :
    Cokleisli.mk unitTagged.toComonad ℕ ⟶ Cokleisli.mk unitTagged.toComonad ℕ :=
  ⟨↾fun x ↦ x.1 + 1⟩

private def double :
    Cokleisli.mk unitTagged.toComonad ℕ ⟶ Cokleisli.mk unitTagged.toComonad ℕ :=
  ⟨↾fun x ↦ x.1 * 2⟩

-- The nonliteral identity deformation evaluates co-Kleisli composition correctly.
example (n : ℕ) :
    (unitTagged.cokleisliToBase.map (increment ≫ double)) n = (n + 1) * 2 := by
  rw [Functor.map_comp]
  rfl

private def boolTagged : CopointedEndofunctor (Type) where
  toFunctor :=
    { obj X := X × Bool
      map f := ↾fun x ↦ (f x.1, x.2)
      map_id X := by apply ConcreteCategory.hom_ext; intro x; rfl
      map_comp f g := by apply ConcreteCategory.hom_ext; intro x; rfl }
  counit :=
    { app X := ↾Prod.fst
      naturality := by intro X Y f; apply ConcreteCategory.hom_ext; intro x; rfl }

private def boolCoalgebra (b : Bool) : boolTagged.Coalgebra where
  X := PUnit
  coaction := ↾fun x ↦ (x, b)
  counit_coaction := by apply ConcreteCategory.hom_ext; intro x; rfl

-- A copointed coalgebra retains genuine section data outside the invertible locus.
example : ¬ Nonempty (boolCoalgebra false ⟶ boolCoalgebra true) := by
  rintro ⟨f⟩
  have h := congrArg (fun k ↦ (k PUnit.unit).2) f.naturality
  change false = true at h
  cases h

private def emptyCounitIso : boolTagged.toFunctor.obj PEmpty ≅ PEmpty where
  hom := boolTagged.counit.app PEmpty
  inv := ↾fun x ↦ PEmpty.elim x
  hom_inv_id := by apply ConcreteCategory.hom_ext; intro x; exact PEmpty.elim x.1
  inv_hom_id := by apply ConcreteCategory.hom_ext; intro x; exact PEmpty.elim x

-- The same noninvertible deformation has a nonempty stable subcategory.
example : boolTagged.isCounitIso PEmpty := emptyCounitIso.isIso_hom

example : Nonempty boolTagged.InvertibleLocus :=
  ⟨⟨PEmpty, emptyCounitIso.isIso_hom⟩⟩

end CopointedEndofunctorTests
