/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.EndConjugation.Monoidal

/-!
# Native association and endpoint transport for end conjugation

The three-associator comparison and its naturality retain all five original
one-cells. Endpoint rebasing uses only its supplied equalities and preserves
the complete Iso and its hom heterogeneously.
-/

public section

noncomputable section

namespace CategoryTheory.Bicategory.EndConjugation

open CategoryTheory Category Bicategory MonoidalCategory

/-- Explicit three-associator reassociation in a bicategory. -/
@[expose]
def fiveFactorAssociationIso
    {B : Type*} [Bicategory B]
    {a b c d e f : B}
    (u : a ⟶ b) (A : b ⟶ c) (M : c ⟶ d)
    (R : d ⟶ e) (v : e ⟶ f) :
    u ≫ ((A ≫ (M ≫ R)) ≫ v) ≅
      (u ≫ A) ≫ (M ≫ (R ≫ v)) :=
  Bicategory.whiskerLeftIso u
      (Bicategory.associator A (M ≫ R) v) ≪≫
    Bicategory.whiskerLeftIso u
      (Bicategory.whiskerLeftIso A
        (Bicategory.associator M R v)) ≪≫
    (Bicategory.associator u A (M ≫ (R ≫ v))).symm

/-- Naturality of the explicit three-associator reassociation. -/
theorem fiveFactorAssociationIso_naturality
    {B : Type*} [Bicategory B]
    {a b c d e f : B}
    (u : a ⟶ b) (A : b ⟶ c)
    {M0 M1 : c ⟶ d} (Γ : M0 ⟶ M1)
    (R : d ⟶ e) (v : e ⟶ f) :
    (fiveFactorAssociationIso u A M0 R v).hom ≫
        (((u ≫ A) ◁ (Γ ▷ (R ≫ v))) ≫
          (fiveFactorAssociationIso u A M1 R v).inv) =
      u ◁ ((A ◁ (Γ ▷ R)) ▷ v) := by
  let η := Γ ▷ R
  have hInner := (Bicategory.whiskerRight_comp_symm Γ R v).symm
  have hOuter :
      (Bicategory.associator A (M0 ≫ R) v).hom ≫
          (A ◁ (η ▷ v)) ≫
            (Bicategory.associator A (M1 ≫ R) v).inv =
        (A ◁ η) ▷ v := by
    have h := congrArg
      (fun k => k ≫ (Bicategory.associator A (M1 ≫ R) v).inv)
      (Bicategory.associator_naturality_middle A η v).symm
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  let middle := u ◁
    ((Bicategory.associator A (M0 ≫ R) v).hom ≫
      ((A ◁ (η ▷ v)) ≫
        (Bicategory.associator A (M1 ≫ R) v).inv))
  have hInnerLiftA :
      (A ◁ (Bicategory.associator M0 R v).hom) ≫
          ((A ◁ (Γ ▷ (R ≫ v))) ≫
            (A ◁ (Bicategory.associator M1 R v).inv)) =
        A ◁ (η ▷ v) := by
    simpa only [Bicategory.whiskerLeft_comp] using
      congrArg (fun k => A ◁ k) hInner
  have hCore :
      (Bicategory.associator A (M0 ≫ R) v).hom ≫
          (((A ◁ (Bicategory.associator M0 R v).hom) ≫
            ((A ◁ (Γ ▷ (R ≫ v))) ≫
              (A ◁ (Bicategory.associator M1 R v).inv))) ≫
            (Bicategory.associator A (M1 ≫ R) v).inv) =
        (Bicategory.associator A (M0 ≫ R) v).hom ≫
          ((A ◁ (η ▷ v)) ≫
            (Bicategory.associator A (M1 ≫ R) v).inv) :=
    congrArg
      (fun k => (Bicategory.associator A (M0 ≫ R) v).hom ≫
        (k ≫ (Bicategory.associator A (M1 ≫ R) v).inv))
      hInnerLiftA
  have h0 :
      (fiveFactorAssociationIso u A M0 R v).hom ≫
          (((u ≫ A) ◁ (Γ ▷ (R ≫ v))) ≫
            (fiveFactorAssociationIso u A M1 R v).inv) =
        middle := by
    dsimp only [middle, η, fiveFactorAssociationIso]
    simpa only [Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv,
      Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerLeftIso_inv,
      Bicategory.associator_naturality_right_assoc,
      Bicategory.whiskerLeft_comp, Category.assoc,
      Iso.inv_hom_id_assoc] using
        congrArg (fun k => u ◁ k) hCore
  have h1 : middle = u ◁ ((A ◁ (Γ ▷ R)) ▷ v) := by
    dsimp only [middle, η]
    simpa only [Bicategory.whiskerLeft_comp] using
      congrArg (fun k => u ◁ k) hOuter
  exact h0.trans h1

/-- Rebase an Iso along equalities of its endpoints. -/
@[expose]
def rebaseIso
    {A : Type*} [Category A] {X X' Y Y' : A}
    (hX : X = X') (hY : Y = Y') (i : X' ≅ Y') : X ≅ Y := by
  cases hX
  cases hY
  exact i

/-- Rebasing preserves the hom component heterogeneously. -/
theorem rebaseIso_hom_heq
    {A : Type*} [Category A] {X X' Y Y' : A}
    (hX : X = X') (hY : Y = Y') (i : X' ≅ Y') :
    HEq (rebaseIso hX hY i).hom i.hom := by
  cases hX
  cases hY
  rfl

end CategoryTheory.Bicategory.EndConjugation
