/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Adjunction.PullbackAssociativityCoherence
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Clients of chosen pullback and dependent-product coherence

The four-category client retains independent object and morphism universes. Slice clients
use only named-arrow pullbacks, arbitrary chosen vertical pullbacks, and the two stated
exponentiable arrows for dependent products. A non-Cartesian square of types exercises the
contravariant comparison. The walking cospan has the required identity pullbacks while lacking
the pullback of its two legs.
-/

set_option autoImplicit false
noncomputable section

open CategoryTheory Limits

attribute [local instance] hasPullback_of_right_iso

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

variable {C : Type u₁} [Category.{v₁} C]
variable {X'' X' X Y' Y : C} {j : X'' ⟶ X'} {i : X' ⟶ X}
variable {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
variable [pb : ChosenPullbacksAlong f] [pb' : ChosenPullbacksAlong f']

example [HasPullbacksAlong g] [HasPullbacksAlong i]
    (sq : CommSq i f' f g) (E : Over Y) :
    ((DependentBeckChevalley.chosenPullbackSquare sq).inv.app E).left ≫
      pullback.fst ((ChosenPullbacksAlong.pullback (self := pb) f).obj E).hom i ≫
        ChosenPullbacksAlong.fst E.hom f =
      ChosenPullbacksAlong.fst ((Over.pullback g).obj E).hom f' ≫ pullback.fst E.hom g := by
  simp

example [HasPullbacksAlong j] [HasPullbacksAlong i] (E : Over Y) {S : Over X''}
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
    [HasPullbacksAlong g] [HasPullbacksAlong i]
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

example {A B D E : C} (f : A ⟶ B) (g : B ⟶ D) (k : D ⟶ E)
    [HasPullbacksAlong f] [HasPullbacksAlong g] [HasPullbacksAlong k] (Z : Over E) :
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

section NonCartesianSquare

private abbrev collapse : Bool ⟶ Unit := ↾fun _ ↦ ()

private theorem commutingSquare : CommSq collapse collapse (𝟙 Unit) (𝟙 Unit) := ⟨rfl⟩

example : ¬ IsPullback collapse collapse (𝟙 Unit) (𝟙 Unit) := by
  intro h
  have he : (↾fun _ : Unit ↦ true) = (↾fun _ : Unit ↦ false) :=
    h.hom_ext (by rfl) (by rfl)
  have bad : true = false := ConcreteCategory.congr_hom he ()
  cases bad

example (E : Over Unit) :
    ((DependentBeckChevalley.pullbackSquare commutingSquare).hom.app E).left ≫
        pullback.fst (pullback.snd E.hom (𝟙 Unit)) collapse ≫
          pullback.fst E.hom (𝟙 Unit) =
      pullback.fst (pullback.snd E.hom (𝟙 Unit)) collapse ≫
        pullback.fst E.hom (𝟙 Unit) :=
  DependentBeckChevalley.pullbackSquareHom_fst_fst commutingSquare E

example (E : Over Unit) :
    (DependentBeckChevalley.pullbackSquare commutingSquare).hom.app E ≫
        (DependentBeckChevalley.pullbackSquare commutingSquare).inv.app E = 𝟙 _ :=
  Iso.hom_inv_id_app _ _

local instance : ChosenPullbacksAlong (𝟙 Unit) := ChosenPullbacksAlong.id Unit
local instance : ChosenPullbacksAlong collapse := ChosenPullbacksAlong.ofHasPullbacksAlong _

example (E : Over Unit) :
    ((DependentBeckChevalley.chosenPullbackSquare commutingSquare).inv.app E).left ≫
        pullback.fst ((ChosenPullbacksAlong.pullback (𝟙 Unit)).obj E).hom collapse ≫
          ChosenPullbacksAlong.fst E.hom (𝟙 Unit) =
      ChosenPullbacksAlong.fst ((Over.pullback (𝟙 Unit)).obj E).hom collapse ≫
        pullback.fst E.hom (𝟙 Unit) :=
  DependentBeckChevalley.chosenPullbackSquare_inv_app_fst_fst commutingSquare E

end NonCartesianSquare

section PartialPullbacks

private theorem walkingCospan_no_pullback :
    ¬ HasPullback WalkingCospan.Hom.inl WalkingCospan.Hom.inr := by
  intro h
  let : HasPullback WalkingCospan.Hom.inl WalkingCospan.Hom.inr := h
  let l := pullback.fst WalkingCospan.Hom.inl WalkingCospan.Hom.inr
  let r := pullback.snd WalkingCospan.Hom.inl WalkingCospan.Hom.inr
  cases e : pullback WalkingCospan.Hom.inl WalkingCospan.Hom.inr with
  | none =>
      have bad : WalkingCospan.one ⟶ WalkingCospan.left := eqToHom e.symm ≫ l
      cases bad
  | some j =>
      cases j with
      | left =>
          have bad : WalkingCospan.left ⟶ WalkingCospan.right := eqToHom e.symm ≫ r
          cases bad
      | right =>
          have bad : WalkingCospan.right ⟶ WalkingCospan.left := eqToHom e.symm ≫ l
          cases bad

example : ¬ HasPullbacks WalkingCospan := by
  intro h
  let : HasPullbacks WalkingCospan := h
  exact walkingCospan_no_pullback inferInstance

example (E : Over WalkingCospan.one) :
    (Over.pullbackId.hom.app E).left = pullback.fst E.hom (𝟙 WalkingCospan.one) :=
  Over.pullbackId_hom_app_left E

example (E : Over WalkingCospan.one) :
    ((Over.pullbackComp (𝟙 WalkingCospan.one) (𝟙 WalkingCospan.one)).hom.app E).left ≫
        pullback.fst (pullback.snd E.hom (𝟙 WalkingCospan.one)) (𝟙 WalkingCospan.one) ≫
          pullback.fst E.hom (𝟙 WalkingCospan.one) =
      pullback.fst E.hom ((𝟙 WalkingCospan.one) ≫ 𝟙 WalkingCospan.one) :=
  Over.pullbackComp_hom_app_fst_fst _ _ E

end PartialPullbacks

end MathlibExtTest.CategoryTheory.Adjunction.PullbackCoherenceTests
