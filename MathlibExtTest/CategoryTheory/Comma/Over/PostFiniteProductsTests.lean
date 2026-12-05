/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Limits.PreservesPullbacksOverMonoBaseChange

/-!
# Clients of fixed-base pullback preservation

The slice clients assume preservation over one base. Pullback/postcomposition clients use only
the named source and image arrows. The monic base-change clients do not assume pullbacks in the
target or monicity of the image base map. The single-cospan client uses its source pullback;
fixed-base descent uses only source pullbacks over the smaller base.
Constant-object comparison clients require finite products, independently of pullbacks.
-/

set_option autoImplicit false

open CategoryTheory Limits CartesianMonoidalCategory

universe v₁ v₂ u₁ u₂

namespace MathlibExtTest.CategoryTheory.Comma.Over.PostFiniteProductsTests

section SliceProducts

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
variable {D : Type u₂} [Category.{v₂} D] [HasPullbacks D]
variable (F : C ⥤ D) (X : C)

attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory

example [PreservesPullbacksOver F X] (A B : Over X) :
    IsIso (CartesianMonoidalCategory.prodComparison (Over.post F (X := X)) A B) := by
  let := preservesFiniteProductsOverPost F X
  infer_instance

example [PreservesPullbacksOver F X] :
    IsIso (CartesianMonoidalCategory.terminalComparison (Over.post F (X := X))) := by
  let := preservesFiniteProductsOverPost F X
  infer_instance

example [PreservesFiniteProducts (Over.post F (X := X))] (A B : Over X) :
    PreservesLimit (cospan A.hom B.hom) F := by
  let := preservesPullbacksOverOfPreservesFiniteProducts F X
  exact PreservesPullbacksOver.preserves A B

example {X Y : C} (f : X ⟶ Y) [PreservesPullbacksOver F Y] (E : Over Y) :
    ((overPostPullbackIso F f).hom.app E).left ≫
      pullback.fst (F.map E.hom) (F.map f) = F.map (pullback.fst E.hom f) := by
  simp

end SliceProducts

section NamedArrowComparison

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

example (F : C ⥤ D) {X Y : C} (f : X ⟶ Y)
    [HasPullbacksAlong f] [HasPullbacksAlong (F.map f)] [PreservesPullbacksOver F Y]
    (E : Over Y) :
    ((overPostPullbackIso F f).hom.app E).left ≫
        pullback.fst (F.map E.hom) (F.map f) = F.map (pullback.fst E.hom f) :=
  overPostPullbackIso_hom_app_left_fst F f E

end NamedArrowComparison

section MonicBaseChange

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

example (F : C ⥤ D) {X Y A B : C} (i : X ⟶ Y) [Mono i]
    (f : A ⟶ X) (g : B ⟶ X) [HasPullback f g]
    [PreservesLimit (cospan (f ≫ i) (g ≫ i)) F] :
    PreservesLimit (cospan f g) F :=
  preservesPullback_of_mono_baseChange F i f g

example (F : C ⥤ D) {X Y : C} (i : X ⟶ Y)
    [∀ {A : C} (f : A ⟶ X), HasPullbacksAlong f]
    [Mono i] [PreservesPullbacksOver F Y] : PreservesPullbacksOver F X :=
  preservesPullbacksOverOfMonoBaseChange F i

example (F : C ⥤ D) {X Y : C} (i : X ⟶ Y)
    [∀ {A : C} (f : A ⟶ X), HasPullbacksAlong f]
    [Mono i] [PreservesPullbacksOver F Y] (A B : Over X) :
    PreservesLimit (cospan A.hom B.hom) F := by
  let := preservesPullbacksOverOfMonoBaseChange F i
  exact PreservesPullbacksOver.preserves A B

end MonicBaseChange

section ConstantObjects

variable {C : Type u₁} [Category.{v₁} C] [HasFiniteProducts C]
variable {D : Type u₂} [Category.{v₂} D] [HasFiniteProducts D]
variable (G : C ⥤ D) [PreservesFiniteProducts G]

example (X Y : C) :
    ((overPostStarIso G X).hom.app Y).left ≫ prod.snd = G.map prod.snd :=
  overPostStarIso_hom_app_left_snd G X Y

example (X : C) {Y Z : C} (f : Y ⟶ Z) :
    (Over.star X ⋙ Over.post G).map f ≫ (overPostStarIso G X).hom.app Z =
      (overPostStarIso G X).hom.app Y ≫ (G ⋙ Over.star (G.obj X)).map f :=
  (overPostStarIso G X).hom.naturality f

end ConstantObjects

end MathlibExtTest.CategoryTheory.Comma.Over.PostFiniteProductsTests
