/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.CategoryTheory.InvertiblyCopointedDistributiveLaw
import Mathlib.CategoryTheory.Monad.Types
import Mathlib.CategoryTheory.Types.Basic

/-!
# Tests for the mixed distributive laws of invertibly copointed endofunctors

The generic tests use an arbitrary invertibly copointed endofunctor and an arbitrary monad. The
concrete tests tag every type with a point, `X ↦ X × PUnit`, whose counit isomorphism is not an
identity, and use the `Option` monad of `ofTypeMonad`.
-/

open CategoryTheory

namespace InvertiblyCopointedDistributiveLawTests

section Generic

universe v u

variable {C : Type u} [Category.{v} C] (D : InvertiblyCopointedEndofunctor C) (T : Monad C)

-- The interchange and its inverse are the two passages through the counit isomorphism.
example (X : C) :
    (D.interchangeIso T).hom.app X =
      T.map (D.counitIso.hom.app X) ≫ D.counitIso.inv.app (T.obj X) :=
  D.interchangeIso_hom_app T X

example (X : C) :
    (D.interchangeIso T).inv.app X =
      D.counitIso.hom.app (T.obj X) ≫ T.map (D.counitIso.inv.app X) :=
  D.interchangeIso_inv_app T X

example (X : C) :
    (T.map (D.counitIso.hom.app X) ≫ D.counitIso.inv.app (T.obj X)) ≫
        (D.counitIso.hom.app (T.obj X) ≫ T.map (D.counitIso.inv.app X)) =
      𝟙 (T.obj (D.toFunctor.obj X)) := by
  simpa only [InvertiblyCopointedEndofunctor.interchangeIso_hom_app,
    InvertiblyCopointedEndofunctor.interchangeIso_inv_app, Functor.comp_obj] using
    (D.interchangeIso T).hom_inv_id_app X

-- The law's natural transformation is the interchange, and its components are isomorphisms
-- with the opposite passage as inverse.
example : (D.mixedDistributiveLaw T).toNatTrans = (D.interchangeIso T).hom := rfl

example (X : C) :
    (D.mixedDistributiveLaw T).app X =
      T.map (D.counitIso.hom.app X) ≫ D.counitIso.inv.app (T.obj X) :=
  D.mixedDistributiveLaw_app T X

example (X : C) : IsIso ((D.mixedDistributiveLaw T).app X) :=
  D.mixedDistributiveLaw_app_isIso T X

example (X : C) :
    inv ((D.mixedDistributiveLaw T).app X) =
      D.counitIso.hom.app (T.obj X) ≫ T.map (D.counitIso.inv.app X) := by
  apply IsIso.inv_eq_of_hom_inv_id
  simpa only [InvertiblyCopointedEndofunctor.mixedDistributiveLaw_app,
    InvertiblyCopointedEndofunctor.interchangeIso_hom_app,
    InvertiblyCopointedEndofunctor.interchangeIso_inv_app, Functor.comp_obj] using
    (D.interchangeIso T).hom_inv_id_app X

-- The comonad lifted to `T`-algebras through an arbitrary monad still has an invertible counit.
example (A : T.Algebra) : IsIso ((D.mixedDistributiveLaw T).liftCounit.app A) := by
  have : IsIso (((D.mixedDistributiveLaw T).liftCounit.app A).f) := by
    rw [MixedDistributiveLaw.liftCounit_app_f]
    change IsIso (D.counitIso.hom.app A.A)
    infer_instance
  exact Monad.algebra_iso_of_iso T _

-- The identity monad gives the identity interchange even when the counit is not an identity.
example (X : C) : (D.mixedDistributiveLaw (Monad.id C)).app X = 𝟙 (D.toFunctor.obj X) := by
  simp only [InvertiblyCopointedEndofunctor.mixedDistributiveLaw_app, Monad.id,
    Functor.id_map, Functor.id_obj, Iso.hom_inv_id_app]

end Generic

section PointTagged

universe u

private def pointTaggedFunctor : Type u ⥤ Type u where
  obj X := X × PUnit.{1}
  map f := ↾fun x ↦ (f x.1, x.2)
  map_id X := by apply ConcreteCategory.hom_ext; intro x; rfl
  map_comp f g := by apply ConcreteCategory.hom_ext; intro x; rfl

private def pointTagged : InvertiblyCopointedEndofunctor (Type u) where
  toFunctor := pointTaggedFunctor
  counitIso := NatIso.ofComponents (fun X ↦
    { hom := ↾Prod.fst
      inv := ↾fun x ↦ (x, PUnit.unit)
      hom_inv_id := by
        apply ConcreteCategory.hom_ext
        rintro ⟨x, ⟨⟩⟩
        rfl
      inv_hom_id := by apply ConcreteCategory.hom_ext; intro x; rfl })
    (by intro X Y f; apply ConcreteCategory.hom_ext; intro x; rfl)

-- The interchange moves the point tag outside `Option`, and its inverse moves it back.
example (x : ℕ) :
    (pointTagged.interchangeIso (ofTypeMonad Option)).hom.app ℕ (some (x, PUnit.unit)) =
      (some x, PUnit.unit) :=
  rfl

example :
    (pointTagged.interchangeIso (ofTypeMonad Option)).hom.app ℕ none = (none, PUnit.unit) :=
  rfl

example (x : ℕ) :
    (pointTagged.interchangeIso (ofTypeMonad Option)).inv.app ℕ (some x, PUnit.unit) =
      some (x, PUnit.unit) :=
  rfl

-- The `Option`-algebra on `ℕ` that sends `none` to `0`.
private def optionAlgebra : (ofTypeMonad Option).Algebra where
  A := ℕ
  a := ↾fun (p : Option ℕ) => p.getD 0
  unit := by
    apply ConcreteCategory.hom_ext
    intro (n : ℕ)
    rfl
  assoc := by
    apply ConcreteCategory.hom_ext
    intro (p : Option (Option ℕ))
    rcases p with _ | _ | n <;> rfl

-- The lifted comonad acts under the point tag.
example :
    ((pointTagged.mixedDistributiveLaw (ofTypeMonad Option)).liftComonadToAlgebra.obj
      optionAlgebra).a none = ((0 : ℕ), PUnit.unit) :=
  rfl

example :
    ((pointTagged.mixedDistributiveLaw (ofTypeMonad Option)).liftComonadToAlgebra.obj
      optionAlgebra).a (some ((5 : ℕ), PUnit.unit)) = ((5 : ℕ), PUnit.unit) :=
  rfl

end PointTagged

end InvertiblyCopointedDistributiveLawTests
