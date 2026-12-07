/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Constant

/-!
# Canonical constant pseudofunctors and their images

Read back the product-section constraints, the image icon, and its adjoint equivalence
at independently universe-polymorphic source, target, and image bicategories.
-/

noncomputable section

open CategoryTheory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

universe uB vB wB uC vC wC uD vD wD

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C] {D : Type uD} [Bicategory.{wD, vD} D]

example (c : C) : constant B c =
    (Bicategory.Prod.sectR c B).toPseudofunctor.comp
      (Bicategory.Prod.fst C B).toPseudofunctor := rfl

example (c : C) (a : B) : (constant B c).obj a = c := constant_obj B c a

example (c : C) {a b : B} (f : a ⟶ b) : (constant B c).map f = 𝟙 c := constant_map B c f

example (c : C) {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    (constant B c).map₂ η = 𝟙 (𝟙 c) := constant_map₂ B c η

example (c : C) (a : B) : (constant B c).mapId a = Iso.refl (𝟙 c) := constant_mapId B c a

example (c : C) {a b d : B} (f : a ⟶ b) (g : b ⟶ d) :
    (constant B c).mapComp f g = (ρ_ (𝟙 c)).symm := constant_mapComp B c f g

example (c : C) :
    pair (constant B c) (Pseudofunctor.id B) = (Bicategory.Prod.sectR c B).toPseudofunctor :=
  constant_pair_id B c

example (c : C) :
    pair (Pseudofunctor.id B) (constant B c) = (Bicategory.Prod.sectL B c).toPseudofunctor :=
  id_pair_constant B c

variable (K : C ⥤ᵖ D) (c : C)

example :
    (K.mapId c).hom ≫ (ρ_ (𝟙 (K.obj c))).inv =
      (K.map₂ (ρ_ (𝟙 c)).inv ≫ (K.mapComp (𝟙 c) (𝟙 c)).hom) ≫
        (K.mapId c).hom ▷ K.map (𝟙 c) ≫ 𝟙 (K.obj c) ◁ (K.mapId c).hom :=
  constantIdentity_composition K c

example : (constantImageSource (B := B) K c).functor = (constant B c).comp K := rfl

example : (constantImageTarget (B := B) K c).functor = constant B (K.obj c) := rfl

example (a b : B) :
    (constantImageSource K c).homFunctor a b ≅ (constantImageTarget K c).homFunctor a b :=
  constantImageHomIso K c a b

example {a b : B} (f : a ⟶ b) : (constantImageHomIso K c a b).app f = K.mapId c :=
  constantImageHomIso_app K c f

example (a : B) :
    (constantImageHomIso K c a a).hom.app (𝟙 a) ≫ ((constantImageTarget K c).unit a).hom =
      ((constantImageSource K c).unit a).hom := constantImage_unit K c a

example {a b d : B} (f : a ⟶ b) (g : b ⟶ d) :
    (constantImageHomIso K c a d).hom.app (f ≫ g) ≫
        ((constantImageTarget K c).compositor f g).hom =
      ((constantImageSource K c).compositor f g).hom ≫
        (constantImageHomIso K c a b).hom.app f ▷
          ((constantImageSource K c).homFunctor b d).obj g ≫
        ((constantImageTarget K c).homFunctor a b).obj f ◁
          (constantImageHomIso K c b d).hom.app g := constantImage_composition K c f g

example : Icon (constantImageSource (B := B) K c) (constantImageTarget K c) :=
  constantImageIcon K c

example : Bicategory.Equivalence (constantImageSource (B := B) K c).onObjects
    (constantImageTarget K c).onObjects := constantImageNormalizedEquivalence K c

example : Bicategory.Equivalence ((constant B c).comp K) (constant B (K.obj c)) :=
  constantImageEquivalence K c

example : HEq (constantImageEquivalence (B := B) K c).hom
    (constantImageIcon (B := B) K c).normalizedStrong := constantImageEquivalence_hom_heq K c

example {a b : B} {f g : a ⟶ b} (η : f ⟶ g) :
    ((constant B c).comp K).map₂ η ▷ (constantImageEquivalence K c).hom.app b ≫
      ((constantImageEquivalence K c).hom.naturality g).hom =
    ((constantImageEquivalence K c).hom.naturality f).hom ≫
      (constantImageEquivalence K c).hom.app a ◁ (constant B (K.obj c)).map₂ η :=
  constantImageEquivalence_twoCell K c η

end CategoryTheory.Pseudofunctor
