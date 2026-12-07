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

public import MathlibExt.CategoryTheory.Tricategory.Basic
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ModIsoApp

/-!
# Kelly's lemma categorified

For the unit 1-cell `𝟙 a` in a tricategory, the left and right unitors agree up to
invertible 3-cell: `lUnit₂ (𝟙 a) ≅ rUnit₂ (𝟙 a)`.  We also give the inverse version and the
conjugations `conjL`, `conjR`, `conjRviaL` needed for Eckmann–Hilton.
Only `TricategoryCells` is assumed; no tricategory axiom is used.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor Pseudofunctor.StrongTrans
open TricategoryStruct TricategoryData TricategoryCells

universe x w v u

namespace Kelly

variable {B : Type u} [TricategoryCells.{x, w, v, u} B] {a : B}

/-- `l⁻¹_f ≫ l_f ≅ 𝟙 f`. -/
def lCounit (f : a ⟶ a) : lUnit₂Inv f ≫ lUnit₂ f ≅ 𝟙 f :=
  Pseudofunctor.modIsoApp (TricategoryData.leftUnitor (a := a) (b := a)).counit f

/-- `r⁻¹_f ≫ r_f ≅ 𝟙 f`. -/
def rCounit (f : a ⟶ a) : rUnit₂Inv f ≫ rUnit₂ f ≅ 𝟙 f :=
  Pseudofunctor.modIsoApp (TricategoryData.rightUnitor (a := a) (b := a)).counit f

/-- `𝟙 (f ≫ 𝟙 a) ≅ r_f ≫ r⁻¹_f`. -/
def rUnitIso (f : a ⟶ a) : 𝟙 (f ≫ 𝟙 a) ≅ rUnit₂ f ≫ rUnit₂Inv f :=
  Pseudofunctor.modIsoApp (TricategoryData.rightUnitor (a := a) (b := a)).unit f

/-- `a⁻¹ ≫ a ≅ 𝟙` at `(𝟙 a, 𝟙 a, 𝟙 a)`. -/
def assocCounit :
    (TricategoryData.associator (a := a) (b := a) (c := a) (d := a)).inv.app (𝟙 a, 𝟙 a, 𝟙 a) ≫
        α_ₜ (𝟙 a) (𝟙 a) (𝟙 a) ≅ 𝟙 (𝟙 a ≫ (𝟙 a ≫ 𝟙 a)) :=
  Pseudofunctor.modIsoApp
    (TricategoryData.associator (a := a) (b := a) (c := a) (d := a)).counit (𝟙 a, 𝟙 a, 𝟙 a)

/-- `⊗` in the first slot carries a cancellation to a cancellation. -/
def wrCancel {f g : a ⟶ a} {p : f ⟶ g} {q : g ⟶ f} (e : p ≫ q ≅ 𝟙 f) (h : a ⟶ a) :
    (p ▷ₜ h) ≫ (q ▷ₜ h) ≅ 𝟙 (f ≫ h) :=
  (whiskerRightComp p q h).symm ≪≫ whiskerRightIso₃ e h ≪≫ whiskerRightId f h

/-- `⊗` in the second slot likewise. -/
def wlCancel (f : a ⟶ a) {g h : a ⟶ a} {p : g ⟶ h} {q : h ⟶ g} (e : p ≫ q ≅ 𝟙 g) :
    (f ◁ₜ p) ≫ (f ◁ₜ q) ≅ 𝟙 (f ≫ g) :=
  (whiskerLeftComp f p q).symm ≪≫ whiskerLeftIso₃ f e ≪≫ whiskerLeftId f g

/-- Conjugating a 1-cell of `T(a,a)` by the adjoint equivalence `l`. -/
def conjL {X Y : a ⟶ a} (p : X ⟶ Y) :
    lUnit₂Inv X ≫ ((𝟙 a ◁ₜ p) ≫ lUnit₂ Y) ≅ p :=
  whiskerLeftIso _ (lUnitNat p) ≪≫ (α_ (lUnit₂Inv X) (lUnit₂ X) p).symm ≪≫
    whiskerRightIso (lCounit X) p ≪≫ λ_ p

/-- Categorified `whiskerLeft_iff`: `𝟙 a ◁ₜ -` reflects isomorphism of 1-cells. -/
def whiskerLeftReflects {X Y : a ⟶ a} {p q : X ⟶ Y} (Γ : (𝟙 a ◁ₜ p) ≅ (𝟙 a ◁ₜ q)) : p ≅ q :=
  (conjL p).symm ≪≫ whiskerLeftIso _ (whiskerRightIso Γ (lUnit₂ Y)) ≪≫ conjL q

/-- Categorified `triangle`: `a ; (I ◁ l_I) ≅ r_I ▷ I`. -/
def stepTriangle :
    α_ₜ (𝟙 a) (𝟙 a) (𝟙 a) ≫ (𝟙 a ◁ₜ lUnit₂ (𝟙 a)) ≅ rUnit₂ (𝟙 a) ▷ₜ 𝟙 a :=
  (λ_ _).symm ≪≫
    whiskerRightIso (wrCancel (rUnitIso (𝟙 a)).symm (𝟙 a)).symm _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso _ (TricategoryCells.unitor (𝟙 a) (𝟙 a)) ≪≫
    ρ_ _

/-- Categorified `rightUnitor_comp`: `a ; (I ◁ r_I) ≅ r_{I≫I}`. -/
def stepRightUnitorComp :
    α_ₜ (𝟙 a) (𝟙 a) (𝟙 a) ≫ (𝟙 a ◁ₜ rUnit₂ (𝟙 a)) ≅ rUnit₂ (𝟙 a ≫ 𝟙 a) :=
  (λ_ _).symm ≪≫
    whiskerRightIso (rUnitIso (𝟙 a ≫ 𝟙 a)) _ ≪≫
    α_ _ _ _ ≪≫
    whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso (TricategoryCells.rightUnitorComp (𝟙 a) (𝟙 a)).symm _ ≪≫
      wlCancel (𝟙 a) (rCounit (𝟙 a))) ≪≫
    ρ_ _

/-- Naturality of `r` at the 1-cell `r_I`. -/
def stepNat :
    (rUnit₂ (𝟙 a) ▷ₜ 𝟙 a) ≫ rUnit₂ (𝟙 a) ≅ rUnit₂ (𝟙 a ≫ 𝟙 a) ≫ rUnit₂ (𝟙 a) :=
  TricategoryData.rightUnitor.hom.naturality (rUnit₂ (𝟙 a))

/-- Categorified `cancel_mono (ρ_ _).hom`. -/
def cancelRUnitRight {X : a ⟶ a} {Z W : X ⟶ 𝟙 a ≫ 𝟙 a}
    (Γ : Z ≫ rUnit₂ (𝟙 a) ≅ W ≫ rUnit₂ (𝟙 a)) : Z ≅ W :=
  (ρ_ Z).symm ≪≫ whiskerLeftIso Z (rUnitIso (𝟙 a)) ≪≫ (α_ Z _ _).symm ≪≫
    whiskerRightIso Γ _ ≪≫ α_ W _ _ ≪≫
    whiskerLeftIso W (rUnitIso (𝟙 a)).symm ≪≫ ρ_ W

/-- Categorified `cancel_epi (α_ _ _ _).hom`. -/
def cancelAssocLeft {W : a ⟶ a} {Z Z' : 𝟙 a ≫ (𝟙 a ≫ 𝟙 a) ⟶ W}
    (Γ : α_ₜ (𝟙 a) (𝟙 a) (𝟙 a) ≫ Z ≅ α_ₜ (𝟙 a) (𝟙 a) (𝟙 a) ≫ Z') : Z ≅ Z' :=
  (λ_ Z).symm ≪≫ whiskerRightIso assocCounit.symm Z ≪≫ α_ _ _ Z ≪≫
    whiskerLeftIso _ Γ ≪≫ (α_ _ _ Z').symm ≪≫
    whiskerRightIso assocCounit Z' ≪≫ λ_ Z'

/-- Kelly's lemma, categorified: `lUnit₂ (𝟙 a) ≅ rUnit₂ (𝟙 a)`. Uses only `TricategoryCells`. -/
def unitorsIso : lUnit₂ (𝟙 a) ≅ rUnit₂ (𝟙 a) :=
  whiskerLeftReflects <| cancelAssocLeft <| cancelRUnitRight <|
    whiskerRightIso stepTriangle _ ≪≫ stepNat ≪≫
      whiskerRightIso stepRightUnitorComp.symm _

/-- Naturality of `r` at a 1-cell into the unit. -/
def rUnitNat {X : a ⟶ a} (p : X ⟶ 𝟙 a) :
    (p ▷ₜ 𝟙 a) ≫ rUnit₂ (𝟙 a) ≅ rUnit₂ X ≫ p :=
  TricategoryData.rightUnitor.hom.naturality p

/-- Conjugating `- ▷ₜ 𝟙 a` down to `End(I)`. -/
def conjR (η : 𝟙 a ⟶ 𝟙 a) :
    rUnit₂Inv (𝟙 a) ≫ ((η ▷ₜ 𝟙 a) ≫ rUnit₂ (𝟙 a)) ≅ η :=
  whiskerLeftIso _ (rUnitNat η) ≪≫ (α_ (rUnit₂Inv (𝟙 a)) (rUnit₂ (𝟙 a)) η).symm ≪≫
    whiskerRightIso (rCounit (𝟙 a)) η ≪≫ λ_ η

/-- Categorified `unitors_inv_equal`: `lUnit₂Inv (𝟙 a) ≅ rUnit₂Inv (𝟙 a)`. -/
def unitorsInvIso : lUnit₂Inv (𝟙 a) ≅ rUnit₂Inv (𝟙 a) :=
  (ρ_ _).symm ≪≫ whiskerLeftIso _ (rUnitIso (𝟙 a)) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (whiskerLeftIso _ unitorsIso.symm) _ ≪≫
    whiskerRightIso (lCounit (𝟙 a)) _ ≪≫ λ_ _

/-- `- ▷ₜ 𝟙 a` conjugated by `l`, not by `r`. -/
def conjRviaL (η : 𝟙 a ⟶ 𝟙 a) :
    lUnit₂Inv (𝟙 a) ≫ ((η ▷ₜ 𝟙 a) ≫ lUnit₂ (𝟙 a)) ≅ η :=
  whiskerRightIso unitorsInvIso _ ≪≫
    whiskerLeftIso _ (whiskerLeftIso _ unitorsIso) ≪≫ conjR η

end Kelly

end CategoryTheory
