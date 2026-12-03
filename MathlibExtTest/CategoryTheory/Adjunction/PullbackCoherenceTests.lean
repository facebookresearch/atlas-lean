/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Adjunction.PullbackAssociativityCoherence

/-!
# Clients of chosen pullback and dependent-product coherence

The four-category client retains independent object and morphism universes. Slice clients
use arbitrary chosen vertical pullbacks and only the two stated exponentiable arrows.
No locally Cartesian closed category, topos, or concrete geometric model is assumed.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory Limits

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

namespace MathlibExtTest.CategoryTheory.Adjunction.PullbackCoherenceTests

section Mates

variable {A : Type u₁} {B : Type u₂} {C : Type u₃} {D : Type u₄}
variable [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} C] [Category.{v₄} D]
variable {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
variable {K : C ⥤ A} {G : A ⥤ C} {M : D ⥤ B} {H : B ⥤ D}

example (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adjG : K ⊣ G) (adjH : M ⊣ H)
    (S : Adjunction.ExactMateSquare adjG adjH L₁ L₂) :
    (S.horizontalMateIso adj₁ adj₂).hom ≫
      ((adjG.comp adj₁).rightAdjointUniq
        ((adj₂.comp adjH).ofNatIsoLeft S.left)).inv = 𝟙 _ := by
  rw [S.horizontalMateIso_eq_rightAdjointUniq adj₁ adj₂]
  simp

end Mates

section Slices

variable {C : Type u₁} [Category.{v₁} C] [HasPullbacks C]
variable {X'' X' X Y' Y : C} {j : X'' ⟶ X'} {i : X' ⟶ X}
variable {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
variable [pb : ChosenPullbacksAlong f] [pb' : ChosenPullbacksAlong f']

example (sq : IsPullback i f' f g) (E : Over Y) :
    ((DependentBeckChevalley.chosenPullbackSquare sq).inv.app E).left ≫
      pullback.fst ((ChosenPullbacksAlong.pullback (self := pb) f).obj E).hom i ≫
        ChosenPullbacksAlong.fst E.hom f =
      ChosenPullbacksAlong.fst ((Over.pullback g).obj E).hom f' ≫ pullback.fst E.hom g := by
  simp

example (E : Over Y) {S : Over X''}
    (a b : S ⟶ (Over.pullback j).obj
      ((Over.pullback i).obj ((ChosenPullbacksAlong.pullback (self := pb) f).obj E)))
    (h : a.left ≫
        pullback.fst
          (pullback.snd ((ChosenPullbacksAlong.pullback (self := pb) f).obj E).hom i) j ≫
          pullback.fst ((ChosenPullbacksAlong.pullback (self := pb) f).obj E).hom i ≫
            ChosenPullbacksAlong.fst E.hom f =
      b.left ≫
        pullback.fst
          (pullback.snd ((ChosenPullbacksAlong.pullback (self := pb) f).obj E).hom i) j ≫
          pullback.fst ((ChosenPullbacksAlong.pullback (self := pb) f).obj E).hom i ≫
            ChosenPullbacksAlong.fst E.hom f) : a = b :=
  DependentBeckChevalley.pullbackTwiceChosen_over_hom_ext j i f E h

example [ExponentiableMorphism f] [ExponentiableMorphism f']
    (sq : IsPullback i f' f g) :
    (DependentBeckChevalley.dependentProductMateIso sq).hom ≫
      (DependentBeckChevalley.dependentProduct sq).inv = 𝟙 _ := by
  rw [DependentBeckChevalley.dependentProductMateIso_eq_dependentProduct]
  simp

example [ExponentiableMorphism f] [ExponentiableMorphism f']
    [ChosenPullbacksAlong g] [ChosenPullbacksAlong i] (sq : IsPullback i f' f g) :
    ExponentiableMorphism.pushforward f ⋙ ChosenPullbacksAlong.pullback g ≅
      ChosenPullbacksAlong.pullback i ⋙ ExponentiableMorphism.pushforward f' :=
  DependentBeckChevalley.chosenDependentProduct sq

example {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) (k : D ⟶ E) (Z : Over E) :
    (Over.pullbackComp f (g ≫ k)).hom.app Z ≫
      (Over.pullback f).map ((Over.pullbackComp g k).hom.app Z) ≫
        (Over.pullbackComp f g).inv.app ((Over.pullback k).obj Z) =
      (Over.pullbackAssociator f g k).hom.app Z ≫
        (Over.pullbackComp (f ≫ g) k).hom.app Z := by
  convert congrArg (fun q ↦ q ≫ (Over.pullbackComp f g).inv.app ((Over.pullback k).obj Z))
    (Over.pullbackComp_associativity f g k Z) using 1
  all_goals simp only [Category.assoc, Iso.hom_inv_id_app]
  exact congrArg (fun q ↦ (Over.pullbackAssociator f g k).hom.app Z ≫ q)
    (Category.comp_id ((Over.pullbackComp (f ≫ g) k).hom.app Z)).symm

end Slices

end MathlibExtTest.CategoryTheory.Adjunction.PullbackCoherenceTests
