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

import MathlibExt.CategoryTheory.Tricategory.Morphism.Trihomomorphism.Composition.NaturalityTools

/-!
# Generic naturality tools tests

Compile-time clients pinning the public statements and orientations.
-/

namespace CategoryTheory.Bicategory.NaturalityToolsTests

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

section Steps

variable {a₀ a₁ b₀ b₁ : B} {X : a₀ ⟶ a₁} {Y : b₀ ⟶ b₁}
variable {A₀ B₀ C₀ D₀ E₀ : a₀ ⟶ b₀}
variable {A₁ B₁ C₁ D₁ E₁ : a₁ ⟶ b₁}
variable (nA : X ≫ A₁ ⟶ A₀ ≫ Y) (nB : X ≫ B₁ ⟶ B₀ ≫ Y)
variable (nC : X ≫ C₁ ⟶ C₀ ≫ Y) (nD : X ≫ D₁ ⟶ D₀ ≫ Y)
variable (nE : X ≫ E₁ ⟶ E₀ ≫ Y)
variable (i₀ : A₀ ⟶ B₀) (i₁ : A₁ ⟶ B₁)
variable (j₀ : B₀ ⟶ C₀) (j₁ : B₁ ⟶ C₁)
variable (k₀ : C₀ ⟶ D₀) (k₁ : C₁ ⟶ D₁)
variable (l₀ : D₀ ⟶ E₀) (l₁ : D₁ ⟶ E₁)
variable (hi : nA ≫ (i₀ ▷ Y) = (X ◁ i₁) ≫ nB)
variable (hj : nB ≫ (j₀ ▷ Y) = (X ◁ j₁) ≫ nC)
variable (hk : nC ≫ (k₀ ▷ Y) = (X ◁ k₁) ≫ nD)
variable (hl : nD ≫ (l₀ ▷ Y) = (X ◁ l₁) ≫ nE)

example : nA ≫ ((i₀ ≫ j₀) ▷ Y) =
    (X ◁ (i₁ ≫ j₁)) ≫ nC :=
  twoStepNaturality nA nB nC i₀ i₁ j₀ j₁ hi hj

example : nA ≫ (((i₀ ≫ j₀) ≫ k₀) ▷ Y) =
    (X ◁ ((i₁ ≫ j₁) ≫ k₁)) ≫ nD :=
  threeStepNaturality nA nB nC nD i₀ i₁ j₀ j₁ k₀ k₁ hi hj hk

example : nA ≫ ((((i₀ ≫ j₀) ≫ k₀) ≫ l₀) ▷ Y) =
    (X ◁ (((i₁ ≫ j₁) ≫ k₁) ≫ l₁)) ≫ nE :=
  fourStepNaturality nA nB nC nD nE
    i₀ i₁ j₀ j₁ k₀ k₁ l₀ l₁ hi hj hk hl

end Steps

section Inverse

variable {a₀ a₁ b₀ b₁ : B} {X : a₀ ⟶ a₁} {Y : b₀ ⟶ b₁}
variable {A₀ B₀ : a₀ ⟶ b₀} {A₁ B₁ : a₁ ⟶ b₁}
variable (nA : X ≫ A₁ ⟶ A₀ ≫ Y) (nB : X ≫ B₁ ⟶ B₀ ≫ Y)
variable (i₀ : A₀ ≅ B₀) (i₁ : A₁ ≅ B₁)
variable (h : nA ≫ (i₀.hom ▷ Y) = (X ◁ i₁.hom) ≫ nB)

example : nB ≫ (i₀.inv ▷ Y) = (X ◁ i₁.inv) ≫ nA :=
  isoNaturalityInv nA nB i₀ i₁ h

end Inverse

section Reassociation

variable {s₀ s₁ s₂ s₃ s₄ t₁ t₂ t₃ : B}
variable {X : s₀ ⟶ s₁} {Y : t₃ ⟶ s₄}
variable {A₁ : s₁ ⟶ s₂} {A₀ : s₀ ⟶ t₁} {W : t₁ ⟶ s₂}
variable {B₁ : s₂ ⟶ s₃} {B₀ : t₁ ⟶ t₂} {V : t₂ ⟶ s₃}
variable {C₁ : s₃ ⟶ s₄} {C₀ : t₂ ⟶ t₃}
variable (nA : X ≫ A₁ ≅ A₀ ≫ W)
variable (nB : W ≫ B₁ ≅ B₀ ≫ V)
variable (nC : V ≫ C₁ ≅ C₀ ≫ Y)

example :
    (twoFactorNaturalityIso (twoFactorNaturalityIso nA nB) nC).hom ≫
        ((α_ A₀ B₀ C₀).hom ▷ Y) =
      (X ◁ (α_ A₁ B₁ C₁).hom) ≫
        (twoFactorNaturalityIso nA (twoFactorNaturalityIso nB nC)).hom :=
  threeFactorReassocNaturality nA nB nC

end Reassociation

section HEq

variable {X Y Z : B}

example {p : X ⟶ Y} {f g : Y ⟶ Z} (c : f ⟶ g) :
    HEq (p ◁ c) (p ◁ c) :=
  whiskerLeftCell_heq rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

example {f g : X ⟶ Y} (c : f ⟶ g) {p : Y ⟶ Z} :
    HEq (c ▷ p) (c ▷ p) :=
  whiskerRightCell_heq rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl

variable {o₀ o₁ o₂ o₃ o₄ o₅ : B}
variable {P : o₀ ⟶ o₁} {A' : o₁ ⟶ o₃} {A : o₀ ⟶ o₂}
variable {Q : o₂ ⟶ o₃} {B' : o₃ ⟶ o₅} {B₀ : o₂ ⟶ o₄}
variable {R : o₄ ⟶ o₅}
variable (nA : P ≫ A' ≅ A ≫ Q) (nB : Q ≫ B' ≅ B₀ ≫ R)

example : HEq (twoFactorNaturalityIso nA nB)
    (twoFactorNaturalityIso nA nB) :=
  twoFactorNaturalityIso_heq rfl rfl rfl rfl rfl rfl rfl HEq.rfl HEq.rfl

end HEq

#print axioms CategoryTheory.Bicategory.twoStepNaturality
#print axioms CategoryTheory.Bicategory.threeStepNaturality
#print axioms CategoryTheory.Bicategory.fourStepNaturality
#print axioms CategoryTheory.Bicategory.isoNaturalityInv
#print axioms CategoryTheory.Bicategory.threeFactorReassocNaturality
#print axioms CategoryTheory.Bicategory.whiskerLeftCell_heq
#print axioms CategoryTheory.Bicategory.whiskerRightCell_heq
#print axioms CategoryTheory.Bicategory.twoFactorNaturalityIso_heq

end CategoryTheory.Bicategory.NaturalityToolsTests

namespace CategoryTheory.TricategoryStruct.NaturalityToolsTests

open CategoryTheory Bicategory TricategoryStruct

universe x w v u

variable {V : Type u} [TricategoryData.{x, w, v, u} V]

section Right

variable {a b c : V}
variable {m₀ m₁ m₂ m₃ m₄ m₅ : a ⟶ b}
variable {X : m₀ ⟶ m₁} {A₁ : m₁ ⟶ m₃} {A₀ : m₀ ⟶ m₂}
variable {Y : m₂ ⟶ m₃} {B₁ : m₃ ⟶ m₅} {B₀ : m₂ ⟶ m₄}
variable {Z : m₄ ⟶ m₅}
variable (nA : X ≫ A₁ ≅ A₀ ≫ Y) (nB : Y ≫ B₁ ≅ B₀ ≫ Z)
variable {h h' : b ⟶ c} (s : h ⟶ h')

example :
    (squareTensorRight (twoFactorNaturalityIso nA nB) s).hom ≫
        ((whiskerRightComp A₀ B₀ h).hom ▷ (Z ⊗ₜ s)) =
      ((X ⊗ₜ s) ◁ (whiskerRightComp A₁ B₁ h').hom) ≫
        (twoFactorNaturalityIso
          (squareTensorRight nA s) (squareTensorRight nB s)).hom :=
  whiskerRightComp_twoFactorNaturality nA nB s

end Right

section RightComposition

variable {a b c : V} {m n r : a ⟶ b} (p : m ⟶ n) (q : n ⟶ r)
variable {h h' : b ⟶ c} (w : h ⟶ h')

example :
    (squareTensorRight (Tricategory.TrihomData.slideIota (p ≫ q)) w).hom ≫
        ((whiskerRightComp p q h).hom ▷ (𝟙 r ⊗ₜ w)) =
      ((𝟙 m ⊗ₜ w) ◁ (whiskerRightComp p q h').hom) ≫
        (twoFactorNaturalityIso
          (squareTensorRight (Tricategory.TrihomData.slideIota p) w)
          (squareTensorRight (Tricategory.TrihomData.slideIota q) w)).hom :=
  whiskerRightComp_squareTensorRight_naturality p q w

end RightComposition

section Left

variable {a b c : V}
variable {h h' : a ⟶ b} (s : h ⟶ h')
variable {m₀ m₁ m₂ m₃ m₄ m₅ : b ⟶ c}
variable {X : m₀ ⟶ m₁} {A₁ : m₁ ⟶ m₃} {A₀ : m₀ ⟶ m₂}
variable {Y : m₂ ⟶ m₃} {B₁ : m₃ ⟶ m₅} {B₀ : m₂ ⟶ m₄}
variable {Z : m₄ ⟶ m₅}
variable (nA : X ≫ A₁ ≅ A₀ ≫ Y) (nB : Y ≫ B₁ ≅ B₀ ≫ Z)

example :
    (squareTensorLeft s (twoFactorNaturalityIso nA nB)).hom ≫
        ((whiskerLeftComp h A₀ B₀).hom ▷ (s ⊗ₜ Z)) =
      ((s ⊗ₜ X) ◁ (whiskerLeftComp h' A₁ B₁).hom) ≫
        (twoFactorNaturalityIso
          (squareTensorLeft s nA) (squareTensorLeft s nB)).hom :=
  whiskerLeftComp_twoFactorNaturality s nA nB

end Left

section AssocNatLRebase

variable {a b c d : V} {A₀ A₁ A₂ : a ⟶ b}
variable (p : A₀ ⟶ A₁) (q : A₁ ⟶ A₂)
variable (B : b ⟶ c) (D : c ⟶ d)

example : (TricategoryData.assocNatL (p ≫ q) B D).hom =
    assocNatLCompHomRebased p q B D :=
  assocNatL_comp_hom_rebased p q B D

end AssocNatLRebase

section AssocNatMRebase

variable {a b c d : V} (A : a ⟶ b)
variable {B₀ B₁ B₂ : b ⟶ c} (p : B₀ ⟶ B₁) (q : B₁ ⟶ B₂)
variable (D : c ⟶ d)

example : (TricategoryData.assocNatM A (p ≫ q) D).hom =
    assocNatMCompHomRebased A p q D :=
  assocNatM_comp_hom_rebased A p q D

end AssocNatMRebase

section AssocNatRRebase

variable {a b c d : V} (A : a ⟶ b) (B : b ⟶ c)
variable {D₀ D₁ D₂ : c ⟶ d}
variable (p : D₀ ⟶ D₁) (q : D₁ ⟶ D₂)

example : (TricategoryData.assocNatR A B (p ≫ q)).hom =
    assocNatRCompHomRebased A B p q :=
  assocNatR_comp_hom_rebased A B p q

end AssocNatRRebase

#print axioms CategoryTheory.TricategoryStruct.whiskerRightComp_twoFactorNaturality
#print axioms CategoryTheory.TricategoryStruct.whiskerRightComp_squareTensorRight_naturality
#print axioms CategoryTheory.TricategoryStruct.whiskerLeftComp_twoFactorNaturality
#print axioms CategoryTheory.TricategoryStruct.assocNatL_comp_hom_rebased
#print axioms CategoryTheory.TricategoryStruct.assocNatM_comp_hom_rebased
#print axioms CategoryTheory.TricategoryStruct.assocNatR_comp_hom_rebased

end CategoryTheory.TricategoryStruct.NaturalityToolsTests

namespace CategoryTheory.Tricategory.TrihomData.NaturalityToolsTests

open CategoryTheory Bicategory TricategoryStruct TricategoryData
open CategoryTheory.Tricategory

universe x₁ w₁ v₁ u₁ x₂ w₂ v₂ u₂

variable {S : Type u₁} [TricategoryData.{x₁, w₁, v₁, u₁} S]
  {T : Type u₂} [TricategoryData.{x₂, w₂, v₂, u₂} T]
variable (E : TrihomData S T)
variable {a b c : S} (f : a ⟶ b) {g g' : b ⟶ c}
variable {u v : g ⟶ g'} (Γ : u ⟶ v)

example :
    IsoDressedEq₂
      (E.chiNatWhiskerLeft f u)
      (E.chiNatWhiskerLeft f v)
      (((E.map₁ f ◁◁ₜ E.map₃ Γ) ▷ E.chiApp f g'))
      (E.chiApp f g ◁ E.map₃ (f ◁◁ₜ Γ)) :=
  chiNatWhiskerLeft_dressed E f Γ

#print axioms CategoryTheory.Tricategory.TrihomData.chiNatWhiskerLeft_dressed

end CategoryTheory.Tricategory.TrihomData.NaturalityToolsTests
