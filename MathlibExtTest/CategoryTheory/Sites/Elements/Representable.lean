/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Sites.Elements.Representable

/-!
# Clients of the site of elements of a representable presheaf

The clients use a representation in a value universe independent of the morphism universe of the
base, compare the topology with `J.over X`, transport sheaves with values in an arbitrary category,
and specialize the slice equivalence to the Yoneda sheaf of a subcanonical site, whose fibers are
read at actual arrows to the base.
-/

set_option autoImplicit false

open CategoryTheory Opposite Functor.Elements

universe w v u u₁ v₁

namespace ElementsRepresentableTests

variable {C : Type u} [Category.{v} C] {A : Cᵒᵖ ⥤ Type w} {X : C} (e : A.RepresentableBy X)

-- The functor sends an element to the arrow it represents, and the inverse sends an arrow to its
-- element.
example (U : A.Elementsᵒᵖ) :
    e.elementsOpEquivalence.functor.obj U = Over.mk (e.homEquiv.symm U.unop.val) :=
  e.elementsOpEquivalence_functor_obj U

example (f : Over X) :
    e.elementsOpEquivalence.inverse.obj f = op (A.elementsMk (op f.left) (e.homEquiv f.hom)) :=
  e.elementsOpEquivalence_inverse_obj f

example {U V : A.Elementsᵒᵖ} (g : V ⟶ U) :
    (e.elementsOpEquivalence.functor.map g).left = (π A).leftOp.map g :=
  rfl

example {f f' : Over X} (h : f ⟶ f') :
    (e.elementsOpEquivalence.inverse.map h).unop.hom = h.left.op :=
  rfl

example : e.elementsOpEquivalence.inverse ⋙ (π A).leftOp = Over.forget X :=
  e.elementsOpEquivalence_inverse_comp_π

-- The unit and counit have identity underlying arrows.
example (U : A.Elementsᵒᵖ) :
    (e.elementsOpEquivalence.unitIso.hom.app U).unop.hom = 𝟙 _ :=
  rfl

example (f : Over X) : (e.elementsOpEquivalence.counitIso.hom.app f).left = 𝟙 _ :=
  rfl

example (U : A.Elementsᵒᵖ) :
    (e.elementsOpEquivalence.unitIso.inv.app U).unop.hom = 𝟙 _ :=
  rfl

example (f : Over X) : (e.elementsOpEquivalence.counitIso.inv.app f).left = 𝟙 _ :=
  rfl

example (f : Over X) :
    e.elementsOpEquivalence.unitIso.hom.app (e.elementsOpEquivalence.inverse.obj f) ≫
      e.elementsOpEquivalence.inverse.map (e.elementsOpEquivalence.counitIso.hom.app f) = 𝟙 _ :=
  e.elementsOpEquivalence.unit_inverse_comp f

example (U : A.Elementsᵒᵖ) :
    e.elementsOpEquivalence.functor.map (e.elementsOpEquivalence.unitIso.hom.app U) ≫
      e.elementsOpEquivalence.counitIso.hom.app (e.elementsOpEquivalence.functor.obj U) = 𝟙 _ :=
  e.elementsOpEquivalence.functor_unit_comp U

-- Without a topology, the slice of presheaves over a representable presheaf is the category of
-- presheaves on `Over X`.
example : Over A ≌ ((Over X)ᵒᵖ ⥤ Type w) :=
  (overEquivPresheaf A).trans e.elementsOpEquivalence.op.congrLeft

-- For a locally `w`-small category, `shrinkYoneda.{w}.obj Y` is represented in the independent
-- value universe `w`.
noncomputable example [LocallySmall.{w} C] (Y : C) :
    (shrinkYoneda.{w}.obj Y).Elementsᵒᵖ ≌ Over Y :=
  (shrinkYonedaRepresentableBy Y).elementsOpEquivalence

noncomputable example [LocallySmall.{w} C] (Y : C) :
    Over (shrinkYoneda.{w}.obj Y) ≌ ((Over Y)ᵒᵖ ⥤ Type w) :=
  (overEquivPresheaf _).trans (shrinkYonedaRepresentableBy Y).elementsOpEquivalence.op.congrLeft

variable (J : GrothendieckTopology C)

-- Covering sieves correspond to covering sieves of `J.over X`.
example {f : Over X} (S : Sieve f) :
    S.functorPushforward e.elementsOpEquivalence.inverse ∈ J.elements A _ ↔ S ∈ J.over X f :=
  e.elementsOpEquivalence_inverse_functorPushforward_mem_iff J S

-- Sheaves with values in any category are transported between the two sites.
example (V : Type u₁) [Category.{v₁} V] :
    Sheaf (J.elements A) V ≌ Sheaf (J.over X) V :=
  e.elementsOpEquivalence.sheafCongr (J.elements A) (J.over X) V

example (V : Type u₁) [Category.{v₁} V] (F : Sheaf (J.elements A) V) (f : Over X) :
    ((e.elementsOpEquivalence.sheafCongr (J.elements A) (J.over X) V).functor.obj F).obj.obj
      (op f) = F.obj.obj (op (op (A.elementsMk (op f.left) (e.homEquiv f.hom)))) :=
  rfl

section Sheaf

variable {J} (A : Sheaf J (Type w)) (e : A.obj.RepresentableBy X)

example : Over A ≌ Sheaf (J.over X) (Type w) := Sheaf.overEquivOver A e

example (M : Over A) (f : Over X) :
    ((Sheaf.overEquivOver A e).functor.obj M).obj.obj (op f) =
      {x : M.left.obj.obj (op f.left) // M.hom.hom.app _ x = e.homEquiv f.hom} :=
  Sheaf.overEquivOver_functor_obj_obj_obj A e M f

example (F : Sheaf (J.over X) (Type w)) (Y : Cᵒᵖ) :
    ((Sheaf.overEquivOver A e).inverse.obj F).left.obj.obj Y =
      ((a : A.obj.obj Y) × F.obj.obj (op (Over.mk (e.homEquiv.symm a)))) :=
  Sheaf.overEquivOver_inverse_obj_left_obj_obj A e F Y

end Sheaf

-- On a subcanonical site the Yoneda sheaf of `X` is represented by the identity, and the fiber of
-- `M` over an arrow `f : Y ⟶ X` is the sections of `M.left` over `Y` lying over `f`.
example [J.Subcanonical] (X : C) :
    Over (J.yoneda.obj X) ≌ Sheaf (J.over X) (Type v) :=
  Sheaf.overEquivOver (J.yoneda.obj X) (Functor.RepresentableBy.yoneda X)

example [J.Subcanonical] (X : C) (M : Over (J.yoneda.obj X)) (f : Over X) :
    ((Sheaf.overEquivOver (J.yoneda.obj X) (Functor.RepresentableBy.yoneda X)).functor.obj
      M).obj.obj (op f) = {x : M.left.obj.obj (op f.left) // M.hom.hom.app _ x = f.hom} :=
  rfl

end ElementsRepresentableTests
