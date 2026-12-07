/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.CategoryTheory.Sites.LeftExact
import MathlibExt.CategoryTheory.Sites.LocallyCartesianClosed

/-!
# Consumers of presheaf and sheaf slice closure

The first clients retain independent object, morphism, and value universes. They exercise
arbitrary chosen pullbacks, including an identity pullback that is literally the identity functor,
and the composition comparison for dependent products. The last client asks Mathlib to provide
left exact sheafification at a common value universe for a category with independent sizes.
-/

noncomputable section

open CategoryTheory

universe w v vA u uA r

namespace MathlibExtTest.CategoryTheory.LocallyCartesianClosed.PresheafSlicesTests

section Presheaves

variable {C : Type u} [Category.{v} C] [EssentiallySmall.{w} C]

example (B : Cᵒᵖ ⥤ Type w) [CartesianMonoidalCategory (Over B)] :
    MonoidalClosed (Over B) := Presheaf.overMonoidalClosed B

example {A B : Cᵒᵖ ⥤ Type w} (f : A ⟶ B) [ChosenPullbacksAlong f]
    (S : Over B) (E : Over A) :
    ((ChosenPullbacksAlong.pullback f).obj S ⟶ E) ≃
      (S ⟶ (Presheaf.exponentiableMorphism f).pushforward.obj E) :=
  (Presheaf.exponentiableMorphism f).pullbackPushforwardAdj.homEquiv S E

example (P : Cᵒᵖ ⥤ Type w) : (𝟭 (Over P)).IsLeftAdjoint := by
  let : ChosenPullbacksAlong (𝟙 P) := ChosenPullbacksAlong.id P
  exact ⟨(Presheaf.exponentiableMorphism (𝟙 P)).pushforward,
    ⟨(Presheaf.exponentiableMorphism (𝟙 P)).pullbackPushforwardAdj⟩⟩

private def composedAdjunction {A B D : Cᵒᵖ ⥤ Type w} (f : A ⟶ B) (g : B ⟶ D)
    [ChosenPullbacksAlong f] [ChosenPullbacksAlong g] [ChosenPullbacksAlong (f ≫ g)] :
    ChosenPullbacksAlong.pullback (f ≫ g) ⊣
      (Presheaf.exponentiableMorphism f).pushforward ⋙
        (Presheaf.exponentiableMorphism g).pushforward :=
  ((Presheaf.exponentiableMorphism g).pullbackPushforwardAdj.comp
    (Presheaf.exponentiableMorphism f).pullbackPushforwardAdj).ofNatIsoLeft
      (ChosenPullbacksAlong.pullbackComp f g).symm

example {A B D : Cᵒᵖ ⥤ Type w} (f : A ⟶ B) (g : B ⟶ D)
    [ChosenPullbacksAlong f] [ChosenPullbacksAlong g] [ChosenPullbacksAlong (f ≫ g)] :
    (Presheaf.exponentiableMorphism (f ≫ g)).pushforward ≅
      (Presheaf.exponentiableMorphism f).pushforward ⋙
        (Presheaf.exponentiableMorphism g).pushforward :=
  (Presheaf.exponentiableMorphism (f ≫ g)).pullbackPushforwardAdj.rightAdjointUniq
    (composedAdjunction f g)

example {A B D : Cᵒᵖ ⥤ Type w} (f : A ⟶ B) (g : B ⟶ D)
    [ChosenPullbacksAlong f] [ChosenPullbacksAlong g] [ChosenPullbacksAlong (f ≫ g)] :
    (Presheaf.exponentiableMorphism (f ≫ g)).pullbackPushforwardAdj.unit ≫
      (ChosenPullbacksAlong.pullback (f ≫ g)).whiskerLeft
        ((Presheaf.exponentiableMorphism (f ≫ g)).pullbackPushforwardAdj.rightAdjointUniq
          (composedAdjunction f g)).hom =
      (composedAdjunction f g).unit :=
  Adjunction.unit_rightAdjointUniq_hom _ _

end Presheaves

section Sheaves

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

example {A : Type uA} [Category.{vA} A] [HasSheafify J A] (B : Sheaf J A)
    [CartesianMonoidalCategory (Over B)] [CartesianMonoidalCategory (Over B.obj)]
    [MonoidalClosed (Over B.obj)] : MonoidalClosed (Over B) :=
  Sheaf.overMonoidalClosedOfPresheaf J B

variable [EssentiallySmall.{w} C] [HasSheafify J (Type w)]

example (B : Sheaf J (Type w)) [CartesianMonoidalCategory (Over B)] :
    MonoidalClosed (Over B) := Sheaf.overMonoidalClosed J B

example {A B : Sheaf J (Type w)} (f : A ⟶ B) [ChosenPullbacksAlong f]
    (S : Over B) (E : Over A) :
    ((ChosenPullbacksAlong.pullback f).obj S ⟶ E) ≃
      (S ⟶ (Sheaf.exponentiableMorphism J f).pushforward.obj E) :=
  (Sheaf.exponentiableMorphism J f).pullbackPushforwardAdj.homEquiv S E

example (P : Sheaf J (Type w)) : (𝟭 (Over P)).IsLeftAdjoint := by
  let : ChosenPullbacksAlong (𝟙 P) := ChosenPullbacksAlong.id P
  exact ⟨(Sheaf.exponentiableMorphism J (𝟙 P)).pushforward,
    ⟨(Sheaf.exponentiableMorphism J (𝟙 P)).pullbackPushforwardAdj⟩⟩

end Sheaves

section UnconditionalCommonUniverse

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

example {A B : Sheaf J (Type (max r v u))} (f : A ⟶ B) [ChosenPullbacksAlong f] :
    ExponentiableMorphism f := by
  letI : EssentiallySmall.{max r v u} C := essentiallySmallSelf.{r} C
  exact Sheaf.exponentiableMorphism J f

end UnconditionalCommonUniverse

end MathlibExtTest.CategoryTheory.LocallyCartesianClosed.PresheafSlicesTests
