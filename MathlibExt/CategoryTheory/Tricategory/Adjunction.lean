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
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.App
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.Basic
public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Operations

/-!
# Adjunctions in a tricategory

Two whiskering constructions transport adjunctions of 2-cells along 1-cells:
`adjWhiskerLeft` on the left and `adjWhiskerRight` on the right, both via
`Pseudofunctor.mapAdjunction` applied to a product adjunction. Three canonical
adjunctions supply the coherence data: `adjAssoc` (`α ⊣ α•`), `adjLUnit`
(`λ ⊣ λ•`), and `adjRUnitInv` (`ρ• ⊣ ρ`).

Gurski orientations are preserved: the associator is left adjoint to its
pseudo-inverse, the left unitor is left adjoint to its inverse, and the inverse
right unitor is left adjoint to the right unitor.
-/

@[expose] public section

namespace CategoryTheory

open Bicategory Pseudofunctor TricategoryStruct TricategoryData
open scoped Pseudofunctor.StrongTrans

universe x w v u

namespace TricategoryStruct

variable {B : Type u} [TricategoryStruct.{x, w, v, u} B] {a b c : B}

/-- Whisker an adjunction of 2-cells by a 1-cell on the left.
The unit and counit are those supplied by `Pseudofunctor.mapAdjunction`
applied to the product adjunction `𝟙 f ⊣ 𝟙 f` times `p ⊣ q`. -/
def adjWhiskerLeft (f : a ⟶ b) {P Q : b ⟶ c} {p : P ⟶ Q} {q : Q ⟶ P}
    (adj : p ⊣ q) : (f ◁ₜ p) ⊣ (f ◁ₜ q) :=
  comp'.mapAdjunction (Bicategory.Adjunction.prodAdj (Bicategory.Adjunction.id f) adj)

/-- Whisker an adjunction of 2-cells by a 1-cell on the right. -/
def adjWhiskerRight {P Q : a ⟶ b} {p : P ⟶ Q} {q : Q ⟶ P}
    (adj : p ⊣ q) (h : b ⟶ c) : (p ▷ₜ h) ⊣ (q ▷ₜ h) :=
  comp'.mapAdjunction (Bicategory.Adjunction.prodAdj adj (Bicategory.Adjunction.id h))

@[simp] lemma adjWhiskerLeft_unit (f : a ⟶ b) {P Q : b ⟶ c} {p : P ⟶ Q} {q : Q ⟶ P}
    (adj : p ⊣ q) :
    (adjWhiskerLeft f adj).unit = (comp'.mapAdjunction
      (Bicategory.Adjunction.prodAdj (Bicategory.Adjunction.id f) adj)).unit := rfl

@[simp] lemma adjWhiskerLeft_counit (f : a ⟶ b) {P Q : b ⟶ c} {p : P ⟶ Q} {q : Q ⟶ P}
    (adj : p ⊣ q) :
    (adjWhiskerLeft f adj).counit = (comp'.mapAdjunction
      (Bicategory.Adjunction.prodAdj (Bicategory.Adjunction.id f) adj)).counit := rfl

@[simp] lemma adjWhiskerRight_unit {P Q : a ⟶ b} {p : P ⟶ Q} {q : Q ⟶ P}
    (adj : p ⊣ q) (h : b ⟶ c) :
    (adjWhiskerRight adj h).unit = (comp'.mapAdjunction
      (Bicategory.Adjunction.prodAdj adj (Bicategory.Adjunction.id h))).unit := rfl

@[simp] lemma adjWhiskerRight_counit {P Q : a ⟶ b} {p : P ⟶ Q} {q : Q ⟶ P}
    (adj : p ⊣ q) (h : b ⟶ c) :
    (adjWhiskerRight adj h).counit = (comp'.mapAdjunction
      (Bicategory.Adjunction.prodAdj adj (Bicategory.Adjunction.id h))).counit := rfl

end TricategoryStruct

namespace TricategoryData

variable {B : Type u} [TricategoryData.{x, w, v, u} B] {a b c d : B}

/-- Gurski's `a•`: chosen pseudo-inverse of the associator. -/
abbrev assoc₂Inv (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) : f ≫ (g ≫ h) ⟶ (f ≫ g) ≫ h :=
  (associator (B := B)).inv.app (f, g, h)

@[inherit_doc] scoped notation "α_ₜInv" => TricategoryData.assoc₂Inv

/-- `α ⊣ α•`. The associator hom is left adjoint to its inverse. -/
def adjAssoc (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    assoc₂ f g h ⊣ assoc₂Inv f g h :=
  (Bicategory.Equivalence.appEquiv (associator (B := B)) (f, g, h)).toAdjunction

/-- `λ ⊣ λ•`. The left unitor hom is left adjoint to its inverse. -/
def adjLUnit (f : a ⟶ b) : lUnit₂ f ⊣ lUnit₂Inv f :=
  (Bicategory.Equivalence.appEquiv (leftUnitor (B := B) (a := a) (b := b)) f).toAdjunction

/-- `ρ• ⊣ ρ`. The inverse right unitor is left adjoint to the right unitor. -/
def adjRUnitInv (f : a ⟶ b) : rUnit₂Inv f ⊣ rUnit₂ f :=
  (Bicategory.Equivalence.appEquiv
      ((rightUnitor (B := B) (a := a) (b := b)).symm') f).toAdjunction

@[simp] lemma adjAssoc_unit (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (adjAssoc f g h).unit =
      (Bicategory.Equivalence.appEquiv (associator (B := B)) (f, g, h)).toAdjunction.unit := rfl

@[simp] lemma adjAssoc_counit (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (adjAssoc f g h).counit =
      (Bicategory.Equivalence.appEquiv (associator (B := B)) (f, g, h)).toAdjunction.counit := rfl

@[simp] lemma adjLUnit_unit (f : a ⟶ b) :
    (adjLUnit (B := B) f).unit =
      (Bicategory.Equivalence.appEquiv (leftUnitor (B := B)) f).toAdjunction.unit := rfl

@[simp] lemma adjLUnit_counit (f : a ⟶ b) :
    (adjLUnit (B := B) f).counit =
      (Bicategory.Equivalence.appEquiv (leftUnitor (B := B)) f).toAdjunction.counit := rfl

@[simp] lemma adjRUnitInv_unit (f : a ⟶ b) :
    (adjRUnitInv (B := B) f).unit =
      (Bicategory.Equivalence.appEquiv ((rightUnitor (B := B)).symm') f).toAdjunction.unit := rfl

@[simp] lemma adjRUnitInv_counit (f : a ⟶ b) :
    (adjRUnitInv (B := B) f).counit =
      (Bicategory.Equivalence.appEquiv ((rightUnitor (B := B)).symm') f).toAdjunction.counit := rfl

end TricategoryData

end CategoryTheory
