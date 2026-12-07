/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author : @toskua, Avocado
-/
module

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.EqualityModificationComponents

/-!
# Evaluation of isomorphisms of strong transformations at an object

An isomorphism of strong transformations induces a pointwise isomorphism of
its 1-cell components. The forward and backward 2-cells are the evaluations of
the two underlying modifications, and the inverse laws follow from the
corresponding laws for the modification iso.

## Main definitions

* `Pseudofunctor.modIsoApp` — the isomorphism `η.app x ≅ θ.app x`
  obtained from `η ≅ θ`.
* `Pseudofunctor.inv_as_app_eq` — the inverse component is uniquely
  determined by a right-inverse equation for the forward component.

-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor Pseudofunctor.StrongTrans

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace Pseudofunctor

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F G : B ⥤ᵖ C} {η θ : F ⟶ G}

/-- An isomorphism of strong transformations induces an isomorphism of its
evaluations at any object. -/
@[simps]
def modIsoApp (X : η ≅ θ) (x : B) : η.app x ≅ θ.app x where
  hom := X.hom.as.app x
  inv := X.inv.as.app x
  hom_inv_id := congrArg (fun (m : η ⟶ η) => m.as.app x) X.hom_inv_id
  inv_hom_id := congrArg (fun (m : θ ⟶ θ) => m.as.app x) X.inv_hom_id

/-- The inverse component of a modification iso is determined by any right
inverse of the forward component.

Retained as normal-form API: used to unfold modification iso inverses
in tricategory coherence where direct `modIsoApp` rewriting is needed;
kept for future compatibility. -/
lemma inv_as_app_eq (X : η ≅ θ) (x : B) {r : θ.app x ⟶ η.app x}
    (h : X.hom.as.app x ≫ r = 𝟙 _) : X.inv.as.app x = r := by
  calc X.inv.as.app x = (modIsoApp X x).inv := rfl
    _ = (modIsoApp X x).inv ≫ (modIsoApp X x).hom ≫ r := by
          rw [show (modIsoApp X x).hom ≫ r = 𝟙 _ from h, Category.comp_id]
    _ = r := by rw [← Category.assoc, (modIsoApp X x).inv_hom_id, Category.id_comp]

end Pseudofunctor

end CategoryTheory

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wB vB uB wC vC uC

variable {B : Type uB} [instB : Bicategory.{wB, vB} B]
variable {C : Type uC} [instC : Bicategory.{wC, vC} C]

/-- Evaluate strong transformations and their modifications at an object. -/
def appFunctor (F G : Pseudofunctor B C) (x : B) :
    @Functor
      (@StrongTrans B instB C instC F G)
      (@StrongTrans.homCategory B instB C instC F G)
      (F.obj x ⟶ G.obj x)
      (@Bicategory.homCategory C instC (F.obj x) (G.obj x)) := by
  letI : Category (@StrongTrans B instB C instC F G) :=
    @StrongTrans.homCategory B instB C instC F G
  letI : Category (F.obj x ⟶ G.obj x) :=
    @Bicategory.homCategory C instC (F.obj x) (G.obj x)
  exact
    { obj := fun eta => eta.app x
      map := fun Gamma => Gamma.as.app x
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }

/-- The component functor evaluates the native object component. -/
@[simp]
theorem appFunctor_obj (F G : Pseudofunctor B C) (x : B)
    (eta : @StrongTrans B instB C instC F G) :
    @Functor.obj
      (@StrongTrans B instB C instC F G)
      (@StrongTrans.homCategory B instB C instC F G)
      (F.obj x ⟶ G.obj x)
      (@Bicategory.homCategory C instC (F.obj x) (G.obj x))
      (@appFunctor B instB C instC F G x) eta = eta.app x :=
  rfl

/-- The component functor evaluates the native modification component. -/
@[simp]
theorem appFunctor_map (F G : Pseudofunctor B C) (x : B)
    {eta theta : @StrongTrans B instB C instC F G}
    (Gamma : @StrongTrans.Hom B instB C instC F G eta theta) :
    @Functor.map
      (@StrongTrans B instB C instC F G)
      (@StrongTrans.homCategory B instB C instC F G)
      (F.obj x ⟶ G.obj x)
      (@Bicategory.homCategory C instC (F.obj x) (G.obj x))
      (@appFunctor B instB C instC F G x) eta theta Gamma = Gamma.as.app x :=
  rfl

/-- Iso evaluation is exactly the existing whole-Iso component construction. -/
theorem appFunctor_mapIso (F G : Pseudofunctor B C) (x : B)
    {eta theta : @StrongTrans B instB C instC F G}
    (I : @Iso (@StrongTrans B instB C instC F G)
      (@StrongTrans.homCategory B instB C instC F G) eta theta) :
    @Functor.mapIso
      (@StrongTrans B instB C instC F G)
      (@StrongTrans.homCategory B instB C instC F G)
      (F.obj x ⟶ G.obj x)
      (@Bicategory.homCategory C instC (F.obj x) (G.obj x))
      (@appFunctor B instB C instC F G x) eta theta I =
        @Pseudofunctor.modIsoApp B instB C instC F G eta theta I x := by
  apply @Iso.ext (F.obj x ⟶ G.obj x)
    (@Bicategory.homCategory C instC (F.obj x) (G.obj x))
    (eta.app x) (theta.app x)
  rfl

end CategoryTheory.Pseudofunctor.StrongTrans
