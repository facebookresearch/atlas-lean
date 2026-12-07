/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import MathlibExt.CategoryTheory.Bicategory.EndConjugation
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Monoidal.Functor
import MathlibExt.CategoryTheory.Bicategory.Interchange.Fast

/-!
# Monoidal structure on bicategorical end-conjugation

Generic bridge extending `EndConjugation.conjugationFunctor` with a monoidal
structure between the canonical `EndMonoidal` categories.

The unit iso is built from `e.counit.symm` and the tensor iso reassociates,
cancels `e.hom ≫ e.inv` with `e.unit.symm`, and applies the unitors.
Naturality, associativity, and unitality follow from explicit bicategorical
coherence and the two triangle identities. Bicategorical associators and
unitors are fully qualified to avoid ambiguity with the monoidal ones.
-/

@[expose] public section

namespace CategoryTheory
namespace Bicategory
namespace EndConjugation

open MonoidalCategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- Unit iso for the conjugation monoidal structure, from `e.counit.symm`
followed by the bicategorical left unitor. -/
def conjugationEpsIso (e : a ≌ b) :
    𝟙_ (EndMonoidal b) ≅ (conjugationFunctor e).obj (𝟙_ (EndMonoidal a)) :=
  e.counit.symm ≪≫
    Bicategory.whiskerLeftIso e.inv (Bicategory.leftUnitor e.hom).symm

/-- Tensor iso for the conjugation monoidal structure: reassociate, cancel
`e.hom ≫ e.inv` with `e.unit.symm`, and apply the bicategorical left unitor. -/
def conjugationMuIso (e : a ≌ b) (X Y : EndMonoidal a) :
    (conjugationFunctor e).obj X ⊗ (conjugationFunctor e).obj Y ≅
      (conjugationFunctor e).obj (X ⊗ Y) :=
  Bicategory.associator e.inv (X ≫ e.hom) (e.inv ≫ Y ≫ e.hom) ≪≫
    Bicategory.whiskerLeftIso e.inv
      (Bicategory.associator X e.hom (e.inv ≫ Y ≫ e.hom)) ≪≫
    Bicategory.whiskerLeftIso e.inv
      (Bicategory.whiskerLeftIso X
        (Bicategory.associator e.hom e.inv (Y ≫ e.hom)).symm) ≪≫
    Bicategory.whiskerLeftIso e.inv
      (Bicategory.whiskerLeftIso X
        (Bicategory.whiskerRightIso e.unit.symm (Y ≫ e.hom))) ≪≫
    Bicategory.whiskerLeftIso e.inv
      (Bicategory.whiskerLeftIso X (Bicategory.leftUnitor (Y ≫ e.hom))) ≪≫
    Bicategory.whiskerLeftIso e.inv
      (Bicategory.associator X Y e.hom).symm

/-- Flattened hom for the unit iso. -/
private theorem eps_hom (e : a ≌ b) :
    (conjugationEpsIso e).hom =
      e.counit.inv ≫ e.inv ◁ (Bicategory.leftUnitor e.hom).inv :=
  rfl

/-- Flattened hom for the tensor iso. -/
theorem conjugationMuIso_hom (e : a ≌ b) (X Y : EndMonoidal a) :
    (conjugationMuIso e X Y).hom =
      (Bicategory.associator e.inv (X ≫ e.hom) (e.inv ≫ Y ≫ e.hom)).hom ≫
      e.inv ◁ (Bicategory.associator X e.hom (e.inv ≫ Y ≫ e.hom)).hom ≫
      e.inv ◁ X ◁ (Bicategory.associator e.hom e.inv (Y ≫ e.hom)).inv ≫
      e.inv ◁ X ◁ (e.unit.inv ▷ (Y ≫ e.hom)) ≫
      e.inv ◁ X ◁ (Bicategory.leftUnitor (Y ≫ e.hom)).hom ≫
      e.inv ◁ (Bicategory.associator X Y e.hom).inv :=
  rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Core monoidal structure on the conjugation functor. -/
def conjugationCoreMonoidal (e : a ≌ b) : (conjugationFunctor e).CoreMonoidal where
  εIso := conjugationEpsIso e
  μIso := conjugationMuIso e
  μIso_hom_natural_left {X Y} f X' := by
    change Bicategory.whiskerRight ((conjugationFunctor e).map f)
          ((conjugationFunctor e).obj X') ≫
        (conjugationMuIso e Y X').hom =
      (conjugationMuIso e X X').hom ≫
        (conjugationFunctor e).map (Bicategory.whiskerRight f X')
    simp only [conjugationMuIso_hom, conjugationFunctor_map]
    dsimp only [conjugationFunctor_obj]
    change Bicategory.whiskerRight
          (Bicategory.whiskerLeft e.inv (Bicategory.whiskerRight f e.hom))
          (e.inv ≫ X' ≫ e.hom) ≫
        (Bicategory.associator e.inv (Y ≫ e.hom) (e.inv ≫ X' ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.associator Y e.hom (e.inv ≫ X' ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft Y
            (Bicategory.associator e.hom e.inv (X' ≫ e.hom)).inv) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft Y
            (Bicategory.whiskerRight e.unit.inv (X' ≫ e.hom))) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft Y
            (Bicategory.leftUnitor (X' ≫ e.hom)).hom) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.associator Y X' e.hom).inv =
      ((Bicategory.associator e.inv (X ≫ e.hom) (e.inv ≫ X' ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.associator X e.hom (e.inv ≫ X' ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft X
            (Bicategory.associator e.hom e.inv (X' ≫ e.hom)).inv) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft X
            (Bicategory.whiskerRight e.unit.inv (X' ≫ e.hom))) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft X
            (Bicategory.leftUnitor (X' ≫ e.hom)).hom) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.associator X X' e.hom).inv) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerRight (Bicategory.whiskerRight f X') e.hom)
    interchange'
  μIso_hom_natural_right {X Y} X' f := by
    change Bicategory.whiskerLeft ((conjugationFunctor e).obj X')
          ((conjugationFunctor e).map f) ≫
        (conjugationMuIso e X' Y).hom =
      (conjugationMuIso e X' X).hom ≫
        (conjugationFunctor e).map (Bicategory.whiskerLeft X' f)
    simp only [conjugationMuIso_hom, conjugationFunctor_map]
    dsimp only [conjugationFunctor_obj]
    change Bicategory.whiskerLeft (e.inv ≫ X' ≫ e.hom)
          (Bicategory.whiskerLeft e.inv (Bicategory.whiskerRight f e.hom)) ≫
        (Bicategory.associator e.inv (X' ≫ e.hom) (e.inv ≫ Y ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.associator X' e.hom (e.inv ≫ Y ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft X'
            (Bicategory.associator e.hom e.inv (Y ≫ e.hom)).inv) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft X'
            (Bicategory.whiskerRight e.unit.inv (Y ≫ e.hom))) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft X'
            (Bicategory.leftUnitor (Y ≫ e.hom)).hom) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.associator X' Y e.hom).inv =
      ((Bicategory.associator e.inv (X' ≫ e.hom) (e.inv ≫ X ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.associator X' e.hom (e.inv ≫ X ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft X'
            (Bicategory.associator e.hom e.inv (X ≫ e.hom)).inv) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft X'
            (Bicategory.whiskerRight e.unit.inv (X ≫ e.hom))) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft X'
            (Bicategory.leftUnitor (X ≫ e.hom)).hom) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.associator X' X e.hom).inv) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerRight (Bicategory.whiskerLeft X' f) e.hom)
    interchange'
  associativity X Y Z := by
    change Bicategory.whiskerRight (conjugationMuIso e X Y).hom
          ((conjugationFunctor e).obj Z) ≫
        (conjugationMuIso e (X ≫ Y) Z).hom ≫
          (conjugationFunctor e).map (Bicategory.associator X Y Z).hom =
      (Bicategory.associator ((conjugationFunctor e).obj X)
        ((conjugationFunctor e).obj Y) ((conjugationFunctor e).obj Z)).hom ≫
        Bicategory.whiskerLeft ((conjugationFunctor e).obj X)
          (conjugationMuIso e Y Z).hom ≫
        (conjugationMuIso e X (Y ≫ Z)).hom
    simp only [conjugationMuIso_hom, conjugationFunctor_map]
    dsimp only [conjugationFunctor_obj]
    change Bicategory.whiskerRight
          ((Bicategory.associator e.inv (X ≫ e.hom)
            (e.inv ≫ Y ≫ e.hom)).hom ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.associator X e.hom (e.inv ≫ Y ≫ e.hom)).hom ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerLeft X
              (Bicategory.associator e.hom e.inv (Y ≫ e.hom)).inv) ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerLeft X
              (Bicategory.whiskerRight e.unit.inv (Y ≫ e.hom))) ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerLeft X
              (Bicategory.leftUnitor (Y ≫ e.hom)).hom) ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.associator X Y e.hom).inv)
          (e.inv ≫ Z ≫ e.hom) ≫
        ((Bicategory.associator e.inv ((X ≫ Y) ≫ e.hom)
          (e.inv ≫ Z ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.associator (X ≫ Y) e.hom (e.inv ≫ Z ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft (X ≫ Y)
            (Bicategory.associator e.hom e.inv (Z ≫ e.hom)).inv) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft (X ≫ Y)
            (Bicategory.whiskerRight e.unit.inv (Z ≫ e.hom))) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft (X ≫ Y)
            (Bicategory.leftUnitor (Z ≫ e.hom)).hom) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.associator (X ≫ Y) Z e.hom).inv) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerRight (Bicategory.associator X Y Z).hom e.hom) =
      (Bicategory.associator (e.inv ≫ X ≫ e.hom) (e.inv ≫ Y ≫ e.hom)
        (e.inv ≫ Z ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft (e.inv ≫ X ≫ e.hom)
          ((Bicategory.associator e.inv (Y ≫ e.hom)
            (e.inv ≫ Z ≫ e.hom)).hom ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.associator Y e.hom (e.inv ≫ Z ≫ e.hom)).hom ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerLeft Y
              (Bicategory.associator e.hom e.inv (Z ≫ e.hom)).inv) ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerLeft Y
              (Bicategory.whiskerRight e.unit.inv (Z ≫ e.hom))) ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerLeft Y
              (Bicategory.leftUnitor (Z ≫ e.hom)).hom) ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.associator Y Z e.hom).inv) ≫
        (Bicategory.associator e.inv (X ≫ e.hom)
          (e.inv ≫ (Y ≫ Z) ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.associator X e.hom
            (e.inv ≫ (Y ≫ Z) ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft X
            (Bicategory.associator e.hom e.inv ((Y ≫ Z) ≫ e.hom)).inv) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft X
            (Bicategory.whiskerRight e.unit.inv ((Y ≫ Z) ≫ e.hom))) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft X
            (Bicategory.leftUnitor ((Y ≫ Z) ≫ e.hom)).hom) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.associator X (Y ≫ Z) e.hom).inv
    interchange'
  left_unitality X := by
    change (Bicategory.leftUnitor (e.inv ≫ X ≫ e.hom)).hom =
      Bicategory.whiskerRight (conjugationEpsIso e).hom
        (e.inv ≫ X ≫ e.hom) ≫
        (conjugationMuIso e (𝟙 a) X).hom ≫
          e.inv ◁ ((Bicategory.leftUnitor X).hom ▷ e.hom)
    simp only [eps_hom, conjugationMuIso_hom]
    change (Bicategory.leftUnitor (e.inv ≫ X ≫ e.hom)).hom =
      Bicategory.whiskerRight
          (e.counit.inv ≫
            Bicategory.whiskerLeft e.inv (Bicategory.leftUnitor e.hom).inv)
          (e.inv ≫ X ≫ e.hom) ≫
        ((Bicategory.associator e.inv (𝟙 a ≫ e.hom) (e.inv ≫ X ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.associator (𝟙 a) e.hom (e.inv ≫ X ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft (𝟙 a)
            (Bicategory.associator e.hom e.inv (X ≫ e.hom)).inv) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft (𝟙 a)
            (Bicategory.whiskerRight e.unit.inv (X ≫ e.hom))) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft (𝟙 a)
            (Bicategory.leftUnitor (X ≫ e.hom)).hom) ≫
        Bicategory.whiskerLeft e.inv (Bicategory.associator (𝟙 a) X e.hom).inv) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerRight (Bicategory.leftUnitor X).hom e.hom)
    have hL : Bicategory.leftZigzag e.counit.inv e.unit.inv =
        (Bicategory.leftUnitor e.inv).hom ≫ (Bicategory.rightUnitor e.inv).inv := by
      simpa only [Bicategory.Equivalence.symm_unit,
        Bicategory.Equivalence.symm_counit,
        Bicategory.Equivalence.symm_hom, Bicategory.Equivalence.symm_inv,
        Iso.symm_hom] using Bicategory.Equivalence.left_triangle_hom e.symm
    have hfactor : ((((
            Bicategory.whiskerRight
              (e.counit.inv ≫
                Bicategory.whiskerLeft e.inv (Bicategory.leftUnitor e.hom).inv)
              (e.inv ≫ X ≫ e.hom) ≫
            (Bicategory.associator e.inv (𝟙 a ≫ e.hom)
              (e.inv ≫ X ≫ e.hom)).hom) ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.associator (𝟙 a) e.hom
              (e.inv ≫ X ≫ e.hom)).hom) ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerLeft (𝟙 a)
              (Bicategory.associator e.hom e.inv (X ≫ e.hom)).inv)) ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerLeft (𝟙 a)
              (Bicategory.whiskerRight e.unit.inv (X ≫ e.hom)))) =
        𝟙 _ ⊗≫ (Bicategory.leftZigzag e.counit.inv e.unit.inv) ▷ (X ≫ e.hom) ⊗≫
          𝟙 _ := by
      bicategory
    simp only [← Category.assoc]
    rw [hfactor, hL]
    simp only [Category.assoc]
    bicategory
  right_unitality X := by
    change (Bicategory.rightUnitor (e.inv ≫ X ≫ e.hom)).hom =
      Bicategory.whiskerLeft (e.inv ≫ X ≫ e.hom) (conjugationEpsIso e).hom ≫
        (conjugationMuIso e X (𝟙 a)).hom ≫
          e.inv ◁ ((Bicategory.rightUnitor X).hom ▷ e.hom)
    simp only [eps_hom, conjugationMuIso_hom]
    change (Bicategory.rightUnitor (e.inv ≫ X ≫ e.hom)).hom =
      Bicategory.whiskerLeft (e.inv ≫ X ≫ e.hom)
          (e.counit.inv ≫
            Bicategory.whiskerLeft e.inv (Bicategory.leftUnitor e.hom).inv) ≫
        ((Bicategory.associator e.inv (X ≫ e.hom)
          (e.inv ≫ 𝟙 a ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.associator X e.hom (e.inv ≫ 𝟙 a ≫ e.hom)).hom ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft X
            (Bicategory.associator e.hom e.inv (𝟙 a ≫ e.hom)).inv) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft X
            (Bicategory.whiskerRight e.unit.inv (𝟙 a ≫ e.hom))) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerLeft X
            (Bicategory.leftUnitor (𝟙 a ≫ e.hom)).hom) ≫
        Bicategory.whiskerLeft e.inv (Bicategory.associator X (𝟙 a) e.hom).inv) ≫
        Bicategory.whiskerLeft e.inv
          (Bicategory.whiskerRight (Bicategory.rightUnitor X).hom e.hom)
    have hR : Bicategory.rightZigzag e.counit.inv e.unit.inv =
        (Bicategory.rightUnitor e.hom).hom ≫ (Bicategory.leftUnitor e.hom).inv := by
      simpa only [Bicategory.Equivalence.symm_unit,
        Bicategory.Equivalence.symm_counit,
        Bicategory.Equivalence.symm_hom, Bicategory.Equivalence.symm_inv,
        Iso.symm_hom] using Bicategory.Equivalence.right_triangle_hom e.symm
    have hfactor : ((((
            Bicategory.whiskerLeft (e.inv ≫ X ≫ e.hom)
              (e.counit.inv ≫
                Bicategory.whiskerLeft e.inv
                  (Bicategory.leftUnitor e.hom).inv) ≫
            (Bicategory.associator e.inv (X ≫ e.hom)
              (e.inv ≫ 𝟙 a ≫ e.hom)).hom) ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.associator X e.hom (e.inv ≫ 𝟙 a ≫ e.hom)).hom) ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerLeft X
              (Bicategory.associator e.hom e.inv (𝟙 a ≫ e.hom)).inv)) ≫
          Bicategory.whiskerLeft e.inv
            (Bicategory.whiskerLeft X
              (Bicategory.whiskerRight e.unit.inv (𝟙 a ≫ e.hom)))) =
        𝟙 _ ⊗≫ (e.inv ≫ X) ◁ Bicategory.rightZigzag e.counit.inv e.unit.inv ⊗≫
          𝟙 _ := by
      bicategory
    simp only [← Category.assoc]
    rw [hfactor, hR]
    simp only [Category.assoc]
    bicategory

/-- Monoidal structure on the conjugation functor. -/
instance conjugationMonoidal (e : a ≌ b) : (conjugationFunctor e).Monoidal :=
  (conjugationCoreMonoidal e).toMonoidal

end EndConjugation
end Bicategory
end CategoryTheory
