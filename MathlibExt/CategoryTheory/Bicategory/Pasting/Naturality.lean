/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


/-
Author: @toskua
Contributor: Avocado
-/

module

import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Slice
public import Mathlib.CategoryTheory.Bicategory.End
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Map2Iso
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Whiskering.Left

/-!
# Two-factor naturality pasting

Two-factor pasting of naturality squares in a bicategory. The arbitrary-2-cell
congruence `twoFactorNaturalityIso_hom_congr` is primitive; the isomorphism
version `twoFactorNaturalityIso_congr` is a short wrapper applying the hom
theorem to `i.hom`, `i'.hom`, `j.hom`, `j'.hom`.

* `twoFactorComparisonIso`
* `twoFactorComparisonHom`
* `twoFactorComparisonHom_vcomp`
* `whiskerLeft_comp_whiskerRight`
* `twoFactorComparisonIso_inv_comp_hom_vcomp`
* `twoFactorComparisonIso_inv_comp_hom`
* `twoFactorNaturalityIso`
* `twoFactorNaturalityIso_hom_congr` (primary, arbitrary 2-cells)
* `twoFactorNaturalityIso_congr` (corollary for isomorphisms)
* `twoFactorNaturalityIso_congr_source`
* `twoFactorNaturalityIso_vertical_congr`
* `twoFactorNaturalityIso_assoc`
* `Pseudofunctor.mapSquare`
* `Pseudofunctor.mapSquare_hom_congr`
* `Pseudofunctor.mapSquare_fourCorner_congr`
* `Pseudofunctor.map_threeFactorNaturalityIso`
* `Pseudofunctor.mapSquare_comp`
-/

@[expose] public section

namespace CategoryTheory
namespace Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]
variable {o₀ o₁ o₂ o₃ o₄ o₅ : B}

/-- Left and right whiskering together preserve vertical composition. -/
theorem whiskerLeft_comp_whiskerRight
    (R : o₀ ⟶ o₁) {f₀ f₁ f₂ : o₁ ⟶ o₂}
    (s : f₀ ⟶ f₁) (t : f₁ ⟶ f₂) (tail : o₂ ⟶ o₃) :
    R ◁ ((s ≫ t) ▷ tail) =
      (R ◁ (s ▷ tail)) ≫ (R ◁ (t ▷ tail)) := by
  rw [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]

/-- Two-factor comparison isomorphism: whisker right then whisker left.

Given `i : A ≅ C` and `j : B ≅ D`, produce `A ≫ B ≅ C ≫ D`. -/
def twoFactorComparisonIso {A C : o₀ ⟶ o₂} {B D : o₂ ⟶ o₄}
    (i : A ≅ C) (j : B ≅ D) : A ≫ B ≅ C ≫ D :=
  whiskerRightIso i B ≪≫ whiskerLeftIso C j

/-- The actual forward two-factor comparison retains both original Iso homs. -/
theorem twoFactorComparisonIso_hom {A C : o₀ ⟶ o₂} {B D : o₂ ⟶ o₄}
    (i : A ≅ C) (j : B ≅ D) :
    (twoFactorComparisonIso i j).hom = (i.hom ▷ B) ≫ (C ◁ j.hom) := rfl

/-- The opposite two-factor comparison retains the original reversed inverse word. -/
theorem twoFactorComparisonIso_inv {A C : o₀ ⟶ o₂} {B D : o₂ ⟶ o₄}
    (i : A ≅ C) (j : B ≅ D) :
    (twoFactorComparisonIso i j).inv = (C ◁ j.inv) ≫ (i.inv ▷ B) := rfl

/-- The native endomorphism tensor Iso is the same complete two-factor comparison. -/
theorem tensorIso_eq_twoFactorComparisonIso {a : B} {f f' g g' : a ⟶ a}
    (i : f ≅ f') (j : g ≅ g') :
    MonoidalCategory.tensorIso i j = twoFactorComparisonIso i j := by
  apply Iso.ext
  rfl

/-- Two-factor comparison hom: whisker right then whisker left.

Given `i : A ⟶ C` and `j : B ⟶ D`, produce `A ≫ B ⟶ C ≫ D`. -/
def twoFactorComparisonHom {A C : o₀ ⟶ o₂} {B D : o₂ ⟶ o₄}
    (i : A ⟶ C) (j : B ⟶ D) : A ≫ B ⟶ C ≫ D :=
  (i ▷ B) ≫ (C ◁ j)

/-- Two-factor comparison preserves vertical composition in both factors. -/
theorem twoFactorComparisonHom_vcomp
    {A C E : o₀ ⟶ o₂} {B D F : o₂ ⟶ o₄}
    (i₁ : A ⟶ C) (i₂ : C ⟶ E) (j₁ : B ⟶ D) (j₂ : D ⟶ F) :
    twoFactorComparisonHom i₁ j₁ ≫ twoFactorComparisonHom i₂ j₂ =
      twoFactorComparisonHom (i₁ ≫ i₂) (j₁ ≫ j₂) := by
  unfold twoFactorComparisonHom
  calc
    ((i₁ ▷ B) ≫ (C ◁ j₁)) ≫ ((i₂ ▷ D) ≫ (E ◁ j₂)) =
        (i₁ ▷ B) ≫ (((C ◁ j₁) ≫ (i₂ ▷ D)) ≫ (E ◁ j₂)) := by
      simp only [Category.assoc]
    _ = (i₁ ▷ B) ≫ (((i₂ ▷ B) ≫ (E ◁ j₁)) ≫ (E ◁ j₂)) := by
      rw [Bicategory.whisker_exchange]
    _ = ((i₁ ▷ B) ≫ (i₂ ▷ B)) ≫ ((E ◁ j₁) ≫ (E ◁ j₂)) := by
      simp only [Category.assoc]
    _ = ((i₁ ≫ i₂) ▷ B) ≫ (E ◁ (j₁ ≫ j₂)) := by
      rw [← Bicategory.comp_whiskerRight, ← Bicategory.whiskerLeft_comp]

/-- Cancelling a two-factor comparison isomorphism from a vertically extended
comparison hom leaves the comparison of the two residual cells. -/
theorem twoFactorComparisonIso_inv_comp_hom_vcomp
    {A₀ A₁ A₂ : o₀ ⟶ o₂} {B₀ B₁ B₂ : o₂ ⟶ o₄}
    (i : A₀ ≅ A₁) (j : B₀ ≅ B₁)
    (p : A₁ ⟶ A₂) (q : B₁ ⟶ B₂) :
    (twoFactorComparisonIso i j).inv ≫
        twoFactorComparisonHom (i.hom ≫ p) (j.hom ≫ q) =
      twoFactorComparisonHom p q := by
  rw [← twoFactorComparisonHom_vcomp]
  change (twoFactorComparisonIso i j).inv ≫
      ((twoFactorComparisonIso i j).hom ≫
        twoFactorComparisonHom p q) =
    twoFactorComparisonHom p q
  exact Iso.inv_hom_id_assoc _ _

/-- Cancelling an invertible comparison in the right factor leaves right
whiskering by the target of that factor. -/
theorem twoFactorComparisonIso_inv_comp_hom
    {A C : o₀ ⟶ o₂} {B D : o₂ ⟶ o₄}
    (i : A ⟶ C) (j : B ≅ D) :
    (twoFactorComparisonIso (Iso.refl A) j).inv ≫
        twoFactorComparisonHom i j.hom =
      i ▷ D := by
  unfold twoFactorComparisonIso twoFactorComparisonHom
  simp only [Iso.trans_inv, Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_inv, Iso.refl_inv,
    Bicategory.id_whiskerRight, Category.comp_id]
  rw [← Category.assoc, Bicategory.whisker_exchange, Category.assoc,
    ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.comp_id]

/-- Two-factor naturality pasting.

Given `nA : X ≫ A' ≅ A ≫ Y` and `nB : Y ≫ B' ≅ B₀ ≫ Z`,
produce `X ≫ (A' ≫ B') ≅ (A ≫ B₀) ≫ Z` by the five-step pasting
`α⁻¹ ≫ (nA ▷ B') ≫ α ≫ (A ◁ nB) ≫ α⁻¹`. -/
def twoFactorNaturalityIso
    {X : o₀ ⟶ o₁} {A' : o₁ ⟶ o₃} {A : o₀ ⟶ o₂} {Y : o₂ ⟶ o₃}
    {B' : o₃ ⟶ o₅} {B₀ : o₂ ⟶ o₄} {Z : o₄ ⟶ o₅}
    (nA : X ≫ A' ≅ A ≫ Y) (nB : Y ≫ B' ≅ B₀ ≫ Z) :
    X ≫ (A' ≫ B') ≅ (A ≫ B₀) ≫ Z :=
  (α_ X A' B').symm ≪≫ whiskerRightIso nA B' ≪≫
    α_ A Y B' ≪≫ whiskerLeftIso A nB ≪≫ (α_ A B₀ Z).symm

/-- Hom congruence of two-factor naturality pasting (primary).

Given 2-cells and face equations, the pastings commute with whiskered comparisons.
This is the substantive proof; the isomorphism version is a corollary applying this
to `i.hom`, `i'.hom`, `j.hom`, `j'.hom`. -/
theorem twoFactorNaturalityIso_hom_congr
    {X : o₀ ⟶ o₁} {A' C' : o₁ ⟶ o₃} {A C : o₀ ⟶ o₂} {Y : o₂ ⟶ o₃}
    {B' D' : o₃ ⟶ o₅} {B₀ D₀ : o₂ ⟶ o₄} {Z : o₄ ⟶ o₅}
    (i : A ⟶ C) (i' : A' ⟶ C') (j : B₀ ⟶ D₀) (j' : B' ⟶ D')
    (nA : X ≫ A' ≅ A ≫ Y) (mA : X ≫ C' ≅ C ≫ Y)
    (nB : Y ≫ B' ≅ B₀ ≫ Z) (mB : Y ≫ D' ≅ D₀ ≫ Z)
    (hA : nA.hom ≫ (i ▷ Y) = (X ◁ i') ≫ mA.hom)
    (hB : nB.hom ≫ (j ▷ Z) = (Y ◁ j') ≫ mB.hom) :
    (twoFactorNaturalityIso nA nB).hom ≫
        (twoFactorComparisonHom i j ▷ Z) =
      (X ◁ twoFactorComparisonHom i' j') ≫
        (twoFactorNaturalityIso mA mB).hom := by
  dsimp [twoFactorNaturalityIso, twoFactorComparisonHom]
  simp only [whiskerLeftIso_hom, whiskerRightIso_hom,
    Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp]
  calc
    _ = (α_ X A' B').inv ≫ (nA.hom ▷ B') ≫ (α_ A Y B').hom ≫
          (A ◁ nB.hom) ≫ (i ▷ (B₀ ≫ Z)) ≫
          (C ◁ (j ▷ Z)) ≫ (α_ C D₀ Z).inv := by bicategory
    _ = (α_ X A' B').inv ≫ (nA.hom ▷ B') ≫ (α_ A Y B').hom ≫
          (i ▷ (Y ≫ B')) ≫ (C ◁ nB.hom) ≫
          (C ◁ (j ▷ Z)) ≫ (α_ C D₀ Z).inv := by
      slice_lhs 4 5 => rw [Bicategory.whisker_exchange]
      simp only [Category.assoc]
    _ = (α_ X A' B').inv ≫ ((nA.hom ≫ (i ▷ Y)) ▷ B') ≫
          (α_ C Y B').hom ≫
          (C ◁ (nB.hom ≫ (j ▷ Z))) ≫ (α_ C D₀ Z).inv := by bicategory
    _ = (α_ X A' B').inv ≫ (((X ◁ i') ≫ mA.hom) ▷ B') ≫
          (α_ C Y B').hom ≫
          (C ◁ ((Y ◁ j') ≫ mB.hom)) ≫ (α_ C D₀ Z).inv := by
      rw [hA, hB]
    _ = (α_ X A' B').inv ≫ ((X ◁ i') ▷ B') ≫
          (mA.hom ▷ B') ≫ ((C ≫ Y) ◁ j') ≫
          (α_ C Y D').hom ≫ (C ◁ mB.hom) ≫ (α_ C D₀ Z).inv := by bicategory
    _ = (α_ X A' B').inv ≫ ((X ◁ i') ▷ B') ≫
          ((X ≫ C') ◁ j') ≫ (mA.hom ▷ D') ≫
          (α_ C Y D').hom ≫ (C ◁ mB.hom) ≫ (α_ C D₀ Z).inv := by
      slice_lhs 3 4 => rw [← Bicategory.whisker_exchange]
      simp only [Category.assoc]
    _ = _ := by bicategory

/-- Congruence of two-factor naturality pasting, isomorphism version.

Given isomorphisms and face equations, the pastings commute with whiskered comparisons.
This is a short wrapper around `twoFactorNaturalityIso_hom_congr` applied to
`i.hom`, `i'.hom`, `j.hom`, `j'.hom`. -/
theorem twoFactorNaturalityIso_congr
    {X : o₀ ⟶ o₁} {A' C' : o₁ ⟶ o₃} {A C : o₀ ⟶ o₂} {Y : o₂ ⟶ o₃}
    {B' D' : o₃ ⟶ o₅} {B₀ D₀ : o₂ ⟶ o₄} {Z : o₄ ⟶ o₅}
    (i : A ≅ C) (i' : A' ≅ C') (j : B₀ ≅ D₀) (j' : B' ≅ D')
    (nA : X ≫ A' ≅ A ≫ Y) (mA : X ≫ C' ≅ C ≫ Y)
    (nB : Y ≫ B' ≅ B₀ ≫ Z) (mB : Y ≫ D' ≅ D₀ ≫ Z)
    (hA : nA.hom ≫ (i.hom ▷ Y) = (X ◁ i'.hom) ≫ mA.hom)
    (hB : nB.hom ≫ (j.hom ▷ Z) = (Y ◁ j'.hom) ≫ mB.hom) :
    (twoFactorNaturalityIso nA nB).hom ≫ ((twoFactorComparisonIso i j).hom ▷ Z) =
      (X ◁ (twoFactorComparisonIso i' j').hom) ≫ (twoFactorNaturalityIso mA mB).hom := by
  simpa [twoFactorComparisonIso, twoFactorComparisonHom,
    whiskerRightIso_hom, whiskerLeftIso_hom] using
    twoFactorNaturalityIso_hom_congr i.hom i'.hom j.hom j'.hom nA mA nB mB hA hB

/-- Source congruence of two-factor naturality pasting.

Given isomorphisms `k : X' ≅ X` and `j : Y' ≅ Y` on the source 1-cells and face
equations relating the two naturality squares, whiskering the pasting of `nA`
and `nB` by `k` on the source recovers the pasting of `mA` and `mB`. -/
theorem twoFactorNaturalityIso_congr_source
    {X X' : o₀ ⟶ o₁} {A' : o₁ ⟶ o₃} {A : o₀ ⟶ o₂}
    {Y Y' : o₂ ⟶ o₃} {B' : o₃ ⟶ o₅} {B₀ : o₂ ⟶ o₄}
    {Z : o₄ ⟶ o₅}
    (k : X' ≅ X) (j : Y' ≅ Y)
    (nA : X ≫ A' ≅ A ≫ Y) (mA : X' ≫ A' ≅ A ≫ Y')
    (nB : Y ≫ B' ≅ B₀ ≫ Z) (mB : Y' ≫ B' ≅ B₀ ≫ Z)
    (hA : (k.hom ▷ A') ≫ nA.hom = mA.hom ≫ (A ◁ j.hom))
    (hB : (j.hom ▷ B') ≫ nB.hom = mB.hom) :
    (whiskerRightIso k (A' ≫ B') ≪≫
        twoFactorNaturalityIso nA nB).hom =
      (twoFactorNaturalityIso mA mB).hom := by
  dsimp [twoFactorNaturalityIso]
  simp only [whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = (α_ X' A' B').inv ≫
          (((k.hom ▷ A') ≫ nA.hom) ▷ B') ≫
          (α_ A Y B').hom ≫ (A ◁ nB.hom) ≫
          (α_ A B₀ Z).inv := by bicategory
    _ = (α_ X' A' B').inv ≫
          ((mA.hom ≫ (A ◁ j.hom)) ▷ B') ≫
          (α_ A Y B').hom ≫ (A ◁ nB.hom) ≫
          (α_ A B₀ Z).inv := by rw [hA]
    _ = (α_ X' A' B').inv ≫ (mA.hom ▷ B') ≫
          (α_ A Y' B').hom ≫
          (A ◁ ((j.hom ▷ B') ≫ nB.hom)) ≫
          (α_ A B₀ Z).inv := by bicategory
    _ = _ := by rw [hB]

/-- Congruence of two-factor naturality pasting when all three vertical cells
are changed by isomorphisms.

The two face equations compare the first and second squares respectively;
the intermediate comparison cancels inside the pasted square, while the
initial and final comparisons remain as the two outer whiskered isomorphisms. -/
theorem twoFactorNaturalityIso_vertical_congr
    {X X' : o₀ ⟶ o₁} {A' : o₁ ⟶ o₃} {A : o₀ ⟶ o₂}
    {Y Y' : o₂ ⟶ o₃} {B' : o₃ ⟶ o₅} {B₀ : o₂ ⟶ o₄}
    {Z Z' : o₄ ⟶ o₅}
    (kX : X ≅ X') (kY : Y ≅ Y') (kZ : Z ≅ Z')
    (nA : X ≫ A' ≅ A ≫ Y) (mA : X' ≫ A' ≅ A ≫ Y')
    (nB : Y ≫ B' ≅ B₀ ≫ Z) (mB : Y' ≫ B' ≅ B₀ ≫ Z')
    (hA : (kX.hom ▷ A') ≫ mA.hom = nA.hom ≫ (A ◁ kY.hom))
    (hB : (kY.hom ▷ B') ≫ mB.hom = nB.hom ≫ (B₀ ◁ kZ.hom)) :
    (whiskerRightIso kX (A' ≫ B')).hom ≫
        (twoFactorNaturalityIso mA mB).hom =
      (twoFactorNaturalityIso nA nB).hom ≫
        (whiskerLeftIso (A ≫ B₀) kZ).hom := by
  dsimp [twoFactorNaturalityIso]
  simp only [whiskerRightIso_hom, whiskerLeftIso_hom]
  calc
    _ = (α_ X A' B').inv ≫
          (((kX.hom ▷ A') ≫ mA.hom) ▷ B') ≫
          (α_ A Y' B').hom ≫ (A ◁ mB.hom) ≫
          (α_ A B₀ Z').inv := by bicategory
    _ = (α_ X A' B').inv ≫
          ((nA.hom ≫ (A ◁ kY.hom)) ▷ B') ≫
          (α_ A Y' B').hom ≫ (A ◁ mB.hom) ≫
          (α_ A B₀ Z').inv := by rw [hA]
    _ = (α_ X A' B').inv ≫ (nA.hom ▷ B') ≫
          (α_ A Y B').hom ≫
          (A ◁ ((kY.hom ▷ B') ≫ mB.hom)) ≫
          (α_ A B₀ Z').inv := by bicategory
    _ = (α_ X A' B').inv ≫ (nA.hom ▷ B') ≫
          (α_ A Y B').hom ≫
          (A ◁ (nB.hom ≫ (B₀ ◁ kZ.hom))) ≫
          (α_ A B₀ Z').inv := by rw [hB]
    _ = _ := by bicategory

/-- Associativity of two-factor naturality pasting.

The two nested parenthesizations `nA ⋆ (nB ⋆ nC)` and `(nA ⋆ nB) ⋆ nC`
agree up to the explicit associator side isos on the source and target
1-cell bracketings. -/
theorem twoFactorNaturalityIso_assoc
    {o₆ o₇ : B}
    {X₀ : o₀ ⟶ o₁} {A₁ : o₁ ⟶ o₃} {A₀ : o₀ ⟶ o₂} {X₁ : o₂ ⟶ o₃}
    {B₁ : o₃ ⟶ o₅} {B₀ : o₂ ⟶ o₄} {X₂ : o₄ ⟶ o₅}
    {C₁ : o₅ ⟶ o₇} {C₀ : o₄ ⟶ o₆} {X₃ : o₆ ⟶ o₇}
    (nA : X₀ ≫ A₁ ≅ A₀ ≫ X₁)
    (nB : X₁ ≫ B₁ ≅ B₀ ≫ X₂)
    (nC : X₂ ≫ C₁ ≅ C₀ ≫ X₃) :
    (twoFactorNaturalityIso nA (twoFactorNaturalityIso nB nC)).hom ≫
        ((α_ A₀ B₀ C₀).inv ▷ X₃) =
      (X₀ ◁ (α_ A₁ B₁ C₁).inv) ≫
        (twoFactorNaturalityIso (twoFactorNaturalityIso nA nB) nC).hom := by
  dsimp only [twoFactorNaturalityIso]
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Bicategory.whiskerLeft_comp,
    Bicategory.comp_whiskerRight, Category.assoc]
  have hWR := Bicategory.whiskerRight_comp_symm nA.hom B₁ C₁
  have eA2 : (α_ (A₀ ≫ X₁) B₁ C₁).inv ≫ (α_ (A₀ ≫ X₁) B₁ C₁).hom = 𝟙 _ :=
    Iso.inv_hom_id _
  have ins2 : (α_ (X₀ ≫ A₁) B₁ C₁).hom ≫ (nA.hom ▷ (B₁ ≫ C₁)) =
      (((nA.hom ▷ B₁) ▷ C₁) ≫ (α_ (A₀ ≫ X₁) B₁ C₁).hom) := by
    calc (α_ (X₀ ≫ A₁) B₁ C₁).hom ≫ (nA.hom ▷ (B₁ ≫ C₁))
        = ((α_ (X₀ ≫ A₁) B₁ C₁).hom ≫ (nA.hom ▷ (B₁ ≫ C₁))) ≫ 𝟙 _ := by
          simp only [Category.comp_id]
      _ = ((α_ (X₀ ≫ A₁) B₁ C₁).hom ≫ (nA.hom ▷ (B₁ ≫ C₁))) ≫
            ((α_ (A₀ ≫ X₁) B₁ C₁).inv ≫ (α_ (A₀ ≫ X₁) B₁ C₁).hom) := by
          rw [eA2]
      _ = ((α_ (X₀ ≫ A₁) B₁ C₁).hom ≫
              ((nA.hom ▷ (B₁ ≫ C₁)) ≫ (α_ (A₀ ≫ X₁) B₁ C₁).inv)) ≫
            (α_ (A₀ ≫ X₁) B₁ C₁).hom := by
          simp only [Category.assoc]
      _ = (((nA.hom ▷ B₁) ▷ C₁) ≫ (α_ (A₀ ≫ X₁) B₁ C₁).hom) := by
          rw [← hWR]
  have eA1 : (α_ (X₀ ≫ A₁) B₁ C₁).inv ≫ (α_ (X₀ ≫ A₁) B₁ C₁).hom = 𝟙 _ :=
    Iso.inv_hom_id _
  have H_a1 : nA.hom ▷ (B₁ ≫ C₁) =
      (α_ (X₀ ≫ A₁) B₁ C₁).inv ≫ ((((nA.hom ▷ B₁) ▷ C₁) ≫
        (α_ (A₀ ≫ X₁) B₁ C₁).hom)) := by
    calc nA.hom ▷ (B₁ ≫ C₁)
        = 𝟙 _ ≫ (nA.hom ▷ (B₁ ≫ C₁)) := (Category.id_comp _).symm
      _ = ((α_ (X₀ ≫ A₁) B₁ C₁).inv ≫ (α_ (X₀ ≫ A₁) B₁ C₁).hom) ≫
            (nA.hom ▷ (B₁ ≫ C₁)) := by
          rw [eA1]
      _ = (α_ (X₀ ≫ A₁) B₁ C₁).inv ≫
            ((α_ (X₀ ≫ A₁) B₁ C₁).hom ≫ (nA.hom ▷ (B₁ ≫ C₁))) := by
          simp only [Category.assoc]
      _ = (α_ (X₀ ≫ A₁) B₁ C₁).inv ≫
            ((((nA.hom ▷ B₁) ▷ C₁) ≫ (α_ (A₀ ≫ X₁) B₁ C₁).hom)) := by
          rw [ins2]
  have H_b1 : (A₀ ◁ (nB.hom ▷ C₁)) =
      (α_ A₀ (X₁ ≫ B₁) C₁).inv ≫ ((((A₀ ◁ nB.hom) ▷ C₁) ≫
        (α_ A₀ (B₀ ≫ X₂) C₁).hom)) :=
    Bicategory.whisker_assoc_symm _ _ _
  have H_c0 : (A₀ ◁ (B₀ ◁ nC.hom)) =
      (α_ A₀ B₀ (X₂ ≫ C₁)).inv ≫ ((((A₀ ≫ B₀) ◁ nC.hom) ≫
        (α_ A₀ B₀ (C₀ ≫ X₃)).hom)) :=
    Bicategory.comp_whiskerLeft_symm _ _ _
  have H_regA : (α_ X₀ A₁ (B₁ ≫ C₁)).inv ≫ (α_ (X₀ ≫ A₁) B₁ C₁).inv =
      (X₀ ◁ (α_ A₁ B₁ C₁).inv) ≫ ((α_ X₀ (A₁ ≫ B₁) C₁).inv ≫
        ((α_ X₀ A₁ B₁).inv ▷ C₁)) := by
    have hP := Bicategory.pentagon_inv_inv_hom_inv_inv X₀ A₁ B₁ C₁
    have eK : ((α_ X₀ A₁ B₁).hom ▷ C₁) ≫ ((α_ X₀ A₁ B₁).inv ▷ C₁) = 𝟙 _ :=
      Bicategory.hom_inv_whiskerRight _ _
    calc (α_ X₀ A₁ (B₁ ≫ C₁)).inv ≫ (α_ (X₀ ≫ A₁) B₁ C₁).inv
        = ((α_ X₀ A₁ (B₁ ≫ C₁)).inv ≫ (α_ (X₀ ≫ A₁) B₁ C₁).inv) ≫ 𝟙 _ :=
          (Category.comp_id _).symm
      _ = ((α_ X₀ A₁ (B₁ ≫ C₁)).inv ≫ (α_ (X₀ ≫ A₁) B₁ C₁).inv) ≫
            (((α_ X₀ A₁ B₁).hom ▷ C₁) ≫ ((α_ X₀ A₁ B₁).inv ▷ C₁)) := by
          rw [eK]
      _ = (((α_ X₀ A₁ (B₁ ≫ C₁)).inv ≫
              (((α_ (X₀ ≫ A₁) B₁ C₁).inv ≫ ((α_ X₀ A₁ B₁).hom ▷ C₁)))) ≫
            ((α_ X₀ A₁ B₁).inv ▷ C₁)) := by
          simp only [Category.assoc]
      _ = ((((X₀ ◁ (α_ A₁ B₁ C₁).inv) ≫ (α_ X₀ (A₁ ≫ B₁) C₁).inv)) ≫
            ((α_ X₀ A₁ B₁).inv ▷ C₁)) := by
          rw [hP]
      _ = (X₀ ◁ (α_ A₁ B₁ C₁).inv) ≫ ((α_ X₀ (A₁ ≫ B₁) C₁).inv ≫
            ((α_ X₀ A₁ B₁).inv ▷ C₁)) := by
          simp only [Category.assoc]
  have H_regB : (α_ (A₀ ≫ X₁) B₁ C₁).hom ≫ ((α_ A₀ X₁ (B₁ ≫ C₁)).hom ≫
      ((A₀ ◁ (α_ X₁ B₁ C₁).inv) ≫ (α_ A₀ (X₁ ≫ B₁) C₁).inv)) =
      (α_ A₀ X₁ B₁).hom ▷ C₁ := by
    have hP := Bicategory.pentagon_inv_hom_hom_hom_hom A₀ X₁ B₁ C₁
    have eK : ((α_ A₀ X₁ B₁).inv ▷ C₁) ≫ ((α_ A₀ X₁ B₁).hom ▷ C₁) = 𝟙 _ :=
      Bicategory.inv_hom_whiskerRight _ _
    have eK' : ((α_ A₀ X₁ B₁).hom ▷ C₁) ≫ ((α_ A₀ X₁ B₁).inv ▷ C₁) = 𝟙 _ :=
      Bicategory.hom_inv_whiskerRight _ _
    have eA : (A₀ ◁ (α_ X₁ B₁ C₁).hom) ≫ (A₀ ◁ (α_ X₁ B₁ C₁).inv) = 𝟙 _ :=
      Bicategory.whiskerLeft_hom_inv _ _
    have eB : (α_ A₀ (X₁ ≫ B₁) C₁).hom ≫ (α_ A₀ (X₁ ≫ B₁) C₁).inv = 𝟙 _ :=
      Iso.hom_inv_id _
    have hKW : ((α_ A₀ X₁ B₁).inv ▷ C₁) ≫
        ((α_ (A₀ ≫ X₁) B₁ C₁).hom ≫ ((α_ A₀ X₁ (B₁ ≫ C₁)).hom ≫
          ((A₀ ◁ (α_ X₁ B₁ C₁).inv) ≫ (α_ A₀ (X₁ ≫ B₁) C₁).inv))) = 𝟙 _ := by
      calc ((α_ A₀ X₁ B₁).inv ▷ C₁) ≫
            ((α_ (A₀ ≫ X₁) B₁ C₁).hom ≫ ((α_ A₀ X₁ (B₁ ≫ C₁)).hom ≫
              ((A₀ ◁ (α_ X₁ B₁ C₁).inv) ≫ (α_ A₀ (X₁ ≫ B₁) C₁).inv)))
          = ((((α_ A₀ X₁ B₁).inv ▷ C₁) ≫
                ((α_ (A₀ ≫ X₁) B₁ C₁).hom ≫ (α_ A₀ X₁ (B₁ ≫ C₁)).hom)) ≫
              (A₀ ◁ (α_ X₁ B₁ C₁).inv)) ≫ (α_ A₀ (X₁ ≫ B₁) C₁).inv := by
            simp only [Category.assoc]
        _ = (((((α_ A₀ (X₁ ≫ B₁) C₁).hom ≫ (A₀ ◁ (α_ X₁ B₁ C₁).hom))) ≫
                (A₀ ◁ (α_ X₁ B₁ C₁).inv)) ≫ (α_ A₀ (X₁ ≫ B₁) C₁).inv) := by
            rw [hP]
        _ = ((((α_ A₀ (X₁ ≫ B₁) C₁).hom ≫
                ((A₀ ◁ (α_ X₁ B₁ C₁).hom) ≫ (A₀ ◁ (α_ X₁ B₁ C₁).inv)))) ≫
              (α_ A₀ (X₁ ≫ B₁) C₁).inv) := by
            simp only [Category.assoc]
        _ = ((((α_ A₀ (X₁ ≫ B₁) C₁).hom ≫ 𝟙 _)) ≫
              (α_ A₀ (X₁ ≫ B₁) C₁).inv) := by
            rw [eA]
        _ = ((α_ A₀ (X₁ ≫ B₁) C₁).hom ≫ (α_ A₀ (X₁ ≫ B₁) C₁).inv) := by
            simp only [Category.comp_id]
        _ = 𝟙 _ := eB
    calc (α_ (A₀ ≫ X₁) B₁ C₁).hom ≫ ((α_ A₀ X₁ (B₁ ≫ C₁)).hom ≫
        ((A₀ ◁ (α_ X₁ B₁ C₁).inv) ≫ (α_ A₀ (X₁ ≫ B₁) C₁).inv))
        = 𝟙 _ ≫ ((α_ (A₀ ≫ X₁) B₁ C₁).hom ≫ ((α_ A₀ X₁ (B₁ ≫ C₁)).hom ≫
          ((A₀ ◁ (α_ X₁ B₁ C₁).inv) ≫ (α_ A₀ (X₁ ≫ B₁) C₁).inv))) := by
          simp only [Category.id_comp]
      _ = (((α_ A₀ X₁ B₁).hom ▷ C₁) ≫ ((α_ A₀ X₁ B₁).inv ▷ C₁)) ≫
            ((α_ (A₀ ≫ X₁) B₁ C₁).hom ≫ ((α_ A₀ X₁ (B₁ ≫ C₁)).hom ≫
              ((A₀ ◁ (α_ X₁ B₁ C₁).inv) ≫ (α_ A₀ (X₁ ≫ B₁) C₁).inv))) := by
          rw [eK']
      _ = ((α_ A₀ X₁ B₁).hom ▷ C₁) ≫
            (((α_ A₀ X₁ B₁).inv ▷ C₁) ≫ ((α_ (A₀ ≫ X₁) B₁ C₁).hom ≫
              ((α_ A₀ X₁ (B₁ ≫ C₁)).hom ≫
                ((A₀ ◁ (α_ X₁ B₁ C₁).inv) ≫ (α_ A₀ (X₁ ≫ B₁) C₁).inv)))) := by
          simp only [Category.assoc]
      _ = ((α_ A₀ X₁ B₁).hom ▷ C₁) ≫ 𝟙 _ := by
          rw [hKW]
      _ = (α_ A₀ X₁ B₁).hom ▷ C₁ := Category.comp_id _
  have H_regC : (α_ A₀ (B₀ ≫ X₂) C₁).hom ≫ ((A₀ ◁ (α_ B₀ X₂ C₁).hom) ≫
      (α_ A₀ B₀ (X₂ ≫ C₁)).inv) =
      (((α_ A₀ B₀ X₂).inv ▷ C₁) ≫ (α_ (A₀ ≫ B₀) X₂ C₁).hom) :=
    Bicategory.pentagon_hom_hom_inv_inv_hom _ _ _ _
  have H_regD : (α_ A₀ B₀ (C₀ ≫ X₃)).hom ≫ ((A₀ ◁ (α_ B₀ C₀ X₃).inv) ≫
      ((α_ A₀ (B₀ ≫ C₀) X₃).inv ≫ ((α_ A₀ B₀ C₀).inv ▷ X₃))) =
      (α_ (A₀ ≫ B₀) C₀ X₃).inv := by
    have hP := Bicategory.pentagon_hom_inv_inv_inv_hom A₀ B₀ C₀ X₃
    have eK : ((α_ A₀ B₀ C₀).hom ▷ X₃) ≫ ((α_ A₀ B₀ C₀).inv ▷ X₃) = 𝟙 _ :=
      Bicategory.hom_inv_whiskerRight _ _
    calc (α_ A₀ B₀ (C₀ ≫ X₃)).hom ≫ ((A₀ ◁ (α_ B₀ C₀ X₃).inv) ≫
          ((α_ A₀ (B₀ ≫ C₀) X₃).inv ≫ ((α_ A₀ B₀ C₀).inv ▷ X₃)))
        = (((α_ A₀ B₀ (C₀ ≫ X₃)).hom ≫ (A₀ ◁ (α_ B₀ C₀ X₃).inv) ≫
              (α_ A₀ (B₀ ≫ C₀) X₃).inv) ≫ ((α_ A₀ B₀ C₀).inv ▷ X₃)) := by
          simp only [Category.assoc]
      _ = ((((α_ (A₀ ≫ B₀) C₀ X₃).inv ≫ ((α_ A₀ B₀ C₀).hom ▷ X₃))) ≫
            ((α_ A₀ B₀ C₀).inv ▷ X₃)) := by
          rw [hP]
      _ = ((α_ (A₀ ≫ B₀) C₀ X₃).inv ≫
            (((α_ A₀ B₀ C₀).hom ▷ X₃) ≫ ((α_ A₀ B₀ C₀).inv ▷ X₃))) := by
          simp only [Category.assoc]
      _ = ((α_ (A₀ ≫ B₀) C₀ X₃).inv ≫ 𝟙 _) := by
          rw [eK]
      _ = (α_ (A₀ ≫ B₀) C₀ X₃).inv := Category.comp_id _
  -- Expand the whiskered homs (`H_a1`, `H_b1`, `H_c0`), then reassociate the
  -- spine inside out (`H_regA` through `H_regD`).
  calc (α_ X₀ A₁ (B₁ ≫ C₁)).inv ≫ (nA.hom ▷ (B₁ ≫ C₁)) ≫
          (α_ A₀ X₁ (B₁ ≫ C₁)).hom ≫ (A₀ ◁ (α_ X₁ B₁ C₁).inv) ≫
          (A₀ ◁ (nB.hom ▷ C₁)) ≫ (A₀ ◁ (α_ B₀ X₂ C₁).hom) ≫
          (A₀ ◁ (B₀ ◁ nC.hom)) ≫ (A₀ ◁ (α_ B₀ C₀ X₃).inv) ≫
          (α_ A₀ (B₀ ≫ C₀) X₃).inv ≫ ((α_ A₀ B₀ C₀).inv ▷ X₃)
      _ = (((α_ X₀ A₁ (B₁ ≫ C₁)).inv ≫
            (α_ (X₀ ≫ A₁) B₁ C₁).inv) ≫
          (((nA.hom ▷ B₁) ▷ C₁) ≫
            ((α_ (A₀ ≫ X₁) B₁ C₁).hom ≫
              ((α_ A₀ X₁ (B₁ ≫ C₁)).hom ≫
                ((A₀ ◁ (α_ X₁ B₁ C₁).inv) ≫
                  ((α_ A₀ (X₁ ≫ B₁) C₁).inv ≫
                    (((A₀ ◁ nB.hom) ▷ C₁) ≫
                      ((α_ A₀ (B₀ ≫ X₂) C₁).hom ≫
                        ((A₀ ◁ (α_ B₀ X₂ C₁).hom) ≫
                          ((α_ A₀ B₀ (X₂ ≫ C₁)).inv ≫
                            (((A₀ ≫ B₀) ◁ nC.hom) ≫
                              ((α_ A₀ B₀ (C₀ ≫ X₃)).hom ≫
                                ((A₀ ◁ (α_ B₀ C₀ X₃).inv) ≫
                                  ((α_ A₀ (B₀ ≫ C₀) X₃).inv ≫
                                    ((α_ A₀ B₀ C₀).inv ▷ X₃))))))))))))))) := by
        rw [H_a1, H_b1, H_c0]; try simp only [Category.assoc]
      _ = (((X₀ ◁ (α_ A₁ B₁ C₁).inv) ≫
            ((α_ X₀ (A₁ ≫ B₁) C₁).inv ≫
              ((α_ X₀ A₁ B₁).inv ▷ C₁))) ≫
          (((nA.hom ▷ B₁) ▷ C₁) ≫
            (((α_ (A₀ ≫ X₁) B₁ C₁).hom ≫
                ((α_ A₀ X₁ (B₁ ≫ C₁)).hom ≫
                  ((A₀ ◁ (α_ X₁ B₁ C₁).inv) ≫
                    (α_ A₀ (X₁ ≫ B₁) C₁).inv))) ≫
              (((A₀ ◁ nB.hom) ▷ C₁) ≫
                ((α_ A₀ (B₀ ≫ X₂) C₁).hom ≫
                  ((A₀ ◁ (α_ B₀ X₂ C₁).hom) ≫
                    ((α_ A₀ B₀ (X₂ ≫ C₁)).inv ≫
                      (((A₀ ≫ B₀) ◁ nC.hom) ≫
                        ((α_ A₀ B₀ (C₀ ≫ X₃)).hom ≫
                          ((A₀ ◁ (α_ B₀ C₀ X₃).inv) ≫
                            ((α_ A₀ (B₀ ≫ C₀) X₃).inv ≫
                              ((α_ A₀ B₀ C₀).inv ▷ X₃)))))))))))) := by
        rw [H_regA]; try simp only [Category.assoc]
      _ = (((X₀ ◁ (α_ A₁ B₁ C₁).inv) ≫
            ((α_ X₀ (A₁ ≫ B₁) C₁).inv ≫
              ((α_ X₀ A₁ B₁).inv ▷ C₁))) ≫
          (((nA.hom ▷ B₁) ▷ C₁) ≫
            (((α_ A₀ X₁ B₁).hom ▷ C₁) ≫
              (((A₀ ◁ nB.hom) ▷ C₁) ≫
                (((α_ A₀ (B₀ ≫ X₂) C₁).hom ≫
                    ((A₀ ◁ (α_ B₀ X₂ C₁).hom) ≫
                      (α_ A₀ B₀ (X₂ ≫ C₁)).inv)) ≫
                  (((A₀ ≫ B₀) ◁ nC.hom) ≫
                    ((α_ A₀ B₀ (C₀ ≫ X₃)).hom ≫
                      ((A₀ ◁ (α_ B₀ C₀ X₃).inv) ≫
                        ((α_ A₀ (B₀ ≫ C₀) X₃).inv ≫
                          ((α_ A₀ B₀ C₀).inv ▷ X₃)))))))))) := by
        rw [H_regB]; try simp only [Category.assoc]
      _ = (((X₀ ◁ (α_ A₁ B₁ C₁).inv) ≫
            ((α_ X₀ (A₁ ≫ B₁) C₁).inv ≫
              ((α_ X₀ A₁ B₁).inv ▷ C₁))) ≫
          (((nA.hom ▷ B₁) ▷ C₁) ≫
            (((α_ A₀ X₁ B₁).hom ▷ C₁) ≫
              (((A₀ ◁ nB.hom) ▷ C₁) ≫
                ((((α_ A₀ B₀ X₂).inv ▷ C₁) ≫
                    (α_ (A₀ ≫ B₀) X₂ C₁).hom) ≫
                  (((A₀ ≫ B₀) ◁ nC.hom) ≫
                    ((α_ A₀ B₀ (C₀ ≫ X₃)).hom ≫
                      ((A₀ ◁ (α_ B₀ C₀ X₃).inv) ≫
                        ((α_ A₀ (B₀ ≫ C₀) X₃).inv ≫
                          ((α_ A₀ B₀ C₀).inv ▷ X₃)))))))))) := by
        rw [H_regC]
      _ = ((X₀ ◁ (α_ A₁ B₁ C₁).inv) ≫
          ((α_ X₀ (A₁ ≫ B₁) C₁).inv ≫
            (((α_ X₀ A₁ B₁).inv ▷ C₁) ≫
              (((nA.hom ▷ B₁) ▷ C₁) ≫
                (((α_ A₀ X₁ B₁).hom ▷ C₁) ≫
                  (((A₀ ◁ nB.hom) ▷ C₁) ≫
                    (((α_ A₀ B₀ X₂).inv ▷ C₁) ≫
                      ((α_ (A₀ ≫ B₀) X₂ C₁).hom ≫
                        (((A₀ ≫ B₀) ◁ nC.hom) ≫
                          (α_ (A₀ ≫ B₀) C₀ X₃).inv))))))))) := by
        rw [H_regD]; try simp only [Category.assoc]

end Bicategory
end CategoryTheory

namespace CategoryTheory.Pseudofunctor

open Bicategory

universe w₁ v₁ u₁ w₂ v₂ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
variable {C : Type u₂} [Bicategory.{w₂, v₂} C]

private lemma map₂Iso_hom {x y : B} {f g : x ⟶ y}
    (H : Pseudofunctor B C) (e : f ≅ g) :
    (H.map₂Iso e).hom = H.map₂ e.hom := rfl

/-- The image of a commuting square under a pseudofunctor, including the
composition constraints at its source and target. -/
def mapSquare (H : Pseudofunctor B C) {x y z w : B}
    {p : x ⟶ y} {q : y ⟶ w} {p' : x ⟶ z} {q' : z ⟶ w}
    (s : p ≫ q ≅ p' ≫ q') :
    H.map p ≫ H.map q ≅ H.map p' ≫ H.map q' :=
  (H.mapComp p q).symm ≪≫ H.map₂Iso s ≪≫ H.mapComp p' q'

/-- Congruence of mapped squares under whiskered comparisons.

Given a hom-level face equation between two naturality squares, the
`mapSquare` images commute with the mapped comparison isos. This is the
`mapSquare` analogue of `twoFactorNaturalityIso_hom_congr`. -/
theorem mapSquare_hom_congr
    (H : Pseudofunctor B C)
    {a b c d : B} {X : a ⟶ b} {Y : c ⟶ d}
    {A₀ B₀ : a ⟶ c} {A₁ B₁ : b ⟶ d}
    (nA : X ≫ A₁ ≅ A₀ ≫ Y) (nB : X ≫ B₁ ≅ B₀ ≫ Y)
    (i₀ : A₀ ≅ B₀) (i₁ : A₁ ≅ B₁)
    (h : nA.hom ≫ (i₀.hom ▷ Y) = (X ◁ i₁.hom) ≫ nB.hom) :
    (H.mapSquare nA).hom ≫ ((H.map₂Iso i₀).hom ▷ H.map Y) =
      (H.map X ◁ (H.map₂Iso i₁).hom) ≫ (H.mapSquare nB).hom := by
  unfold mapSquare
  simp only [Iso.trans_hom, Iso.symm_hom,
    map₂Iso_hom, Category.assoc]
  have hi₀ :
      (H.mapComp A₀ Y).hom ≫ (H.map₂ i₀.hom ▷ H.map Y) =
        H.map₂ (i₀.hom ▷ Y) ≫ (H.mapComp B₀ Y).hom := by
    rw [H.map₂_whisker_right]
    simp
  have hi₁ :
      (H.map X ◁ H.map₂ i₁.hom) ≫ (H.mapComp X B₁).inv =
        (H.mapComp X A₁).inv ≫ H.map₂ (X ◁ i₁.hom) := by
    rw [H.map₂_whisker_left]
    simp
  rw [hi₀]
  conv_rhs =>
    rw [← Category.assoc, hi₁]
  slice_lhs 2 3 => rw [← H.map₂_comp]
  slice_rhs 2 3 => rw [← H.map₂_comp]
  rw [h]

/-- Congruence of mapped squares when all four boundary 1-cells are changed
by isomorphisms. -/
theorem mapSquare_fourCorner_congr
    (H : Pseudofunctor B C)
    {a₀ a₁ b₀ b₁ : B}
    {X X' : a₀ ⟶ a₁} {A₁ B₁ : a₁ ⟶ b₁}
    {A₀ B₀ : a₀ ⟶ b₀} {Y Y' : b₀ ⟶ b₁}
    (nA : X ≫ A₁ ≅ A₀ ≫ Y) (nB : X' ≫ B₁ ≅ B₀ ≫ Y')
    (iX : X ≅ X') (iA₁ : A₁ ≅ B₁)
    (iA₀ : A₀ ≅ B₀) (iY : Y ≅ Y')
    (h : nA.hom ≫
        (Bicategory.twoFactorComparisonIso iA₀ iY).hom =
      (Bicategory.twoFactorComparisonIso iX iA₁).hom ≫ nB.hom) :
    (H.mapSquare nA).hom ≫
        (Bicategory.twoFactorComparisonIso
          (H.map₂Iso iA₀) (H.map₂Iso iY)).hom =
      (Bicategory.twoFactorComparisonIso
          (H.map₂Iso iX) (H.map₂Iso iA₁)).hom ≫
        (H.mapSquare nB).hom := by
  unfold Pseudofunctor.mapSquare Bicategory.twoFactorComparisonIso
  simp only [Iso.trans_hom, Iso.symm_hom,
    map₂Iso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Category.assoc]
  rw [← cancel_epi (H.mapComp X A₁).hom,
    ← cancel_mono (H.mapComp B₀ Y').inv]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.comp_id]
  have hA₀ :
      (H.mapComp A₀ Y).hom ≫ (H.map₂ iA₀.hom ▷ H.map Y) =
        H.map₂ (iA₀.hom ▷ Y) ≫ (H.mapComp B₀ Y).hom := by
    rw [H.map₂_whisker_right]
    simp
  have hY :
      (H.mapComp B₀ Y).hom ≫ (H.map B₀ ◁ H.map₂ iY.hom) =
        H.map₂ (B₀ ◁ iY.hom) ≫ (H.mapComp B₀ Y').hom := by
    rw [H.map₂_whisker_left]
    simp
  have hX :
      (H.mapComp X A₁).hom ≫ (H.map₂ iX.hom ▷ H.map A₁) =
        H.map₂ (iX.hom ▷ A₁) ≫ (H.mapComp X' A₁).hom := by
    rw [H.map₂_whisker_right]
    simp
  have hA₁ :
      (H.mapComp X' A₁).hom ≫ (H.map X' ◁ H.map₂ iA₁.hom) =
        H.map₂ (X' ◁ iA₁.hom) ≫ (H.mapComp X' B₁).hom := by
    rw [H.map₂_whisker_left]
    simp
  slice_lhs 2 3 => rw [hA₀]
  slice_lhs 3 4 => rw [hY]
  slice_rhs 1 2 => rw [hX]
  slice_rhs 2 3 => rw [hA₁]
  simp only [Category.assoc, Iso.hom_inv_id,
    Category.comp_id, ← H.map₂_comp]
  exact congrArg H.map₂ (by
    simpa only [Bicategory.twoFactorComparisonIso, Iso.trans_hom,
      Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
      Category.assoc] using h)

private theorem mapSquare_prefix
    (H : Pseudofunctor B C) {a b c d : B}
    (X : a ⟶ b) (A : b ⟶ c) (B' : c ⟶ d) :
    (H.mapComp X (A ≫ B')).inv ≫ (H.assocRHS X A B').inv ≫
        (H.mapComp (X ≫ A) B').hom =
      (H.map X ◁ (H.mapComp A B').hom) ≫
        (α_ (H.map X) (H.map A) (H.map B')).inv ≫
          ((H.mapComp X A).inv ▷ H.map B') := by
  dsimp only [Pseudofunctor.assocRHS]
  simp

private theorem mapSquare_suffix
    (H : Pseudofunctor B C) {a b c d : B}
    (A : a ⟶ b) (B₀ : b ⟶ c) (Z : c ⟶ d) :
    (H.map A ◁ (H.mapComp B₀ Z).hom) ≫
        (α_ (H.map A) (H.map B₀) (H.map Z)).inv =
      (H.mapComp A (B₀ ≫ Z)).inv ≫ (H.assocRHS A B₀ Z).inv ≫
        (H.mapComp (A ≫ B₀) Z).hom ≫
          ((H.mapComp A B₀).hom ▷ H.map Z) := by
  dsimp only [Pseudofunctor.assocRHS]
  simp

/-- Mapping a two-factor naturality pasting agrees with pasting the two mapped
squares, up to the canonical pseudofunctor composition constraints. -/
theorem map_twoFactorNaturalityIso
    (H : Pseudofunctor B C)
    {o₀ o₁ o₂ o₃ o₄ o₅ : B}
    {X : o₀ ⟶ o₁} {A' : o₁ ⟶ o₃} {A : o₀ ⟶ o₂}
    {Y : o₂ ⟶ o₃} {B' : o₃ ⟶ o₅} {B₀ : o₂ ⟶ o₄}
    {Z : o₄ ⟶ o₅}
    (nA : X ≫ A' ≅ A ≫ Y) (nB : Y ≫ B' ≅ B₀ ≫ Z) :
    (H.mapSquare (Bicategory.twoFactorNaturalityIso nA nB)).hom ≫
        ((H.mapComp A B₀).hom ▷ H.map Z) =
      (H.map X ◁ (H.mapComp A' B').hom) ≫
        (Bicategory.twoFactorNaturalityIso
          (H.mapSquare nA) (H.mapSquare nB)).hom := by
  unfold mapSquare
  simp only [Bicategory.twoFactorNaturalityIso, Iso.trans_hom,
    Iso.symm_hom, map₂Iso_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.whiskerLeftIso_hom,
    PrelaxFunctor.map₂_comp, Pseudofunctor.map₂_associator,
    Pseudofunctor.map₂_associator_inv,
    Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_whisker_right, Category.assoc]
  slice_lhs 1 3 => rw [mapSquare_prefix H X A' B']
  simp only [Bicategory.comp_whiskerRight, Bicategory.whiskerLeft_comp,
    Category.assoc, Iso.inv_hom_id_assoc]
  rw [← mapSquare_suffix H A B₀ Z]

/-- Mapping a three-factor naturality pasting agrees with pasting the three
mapped squares, up to the canonical pseudofunctor composition constraints. -/
theorem map_threeFactorNaturalityIso
    (H : Pseudofunctor B C)
    {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : B}
    {X : x₀ ⟶ y₀} {p : x₀ ⟶ x₁} {p' : y₀ ⟶ y₁}
    {Y : x₁ ⟶ y₁} {q : x₁ ⟶ x₂} {q' : y₁ ⟶ y₂}
    {Z : x₂ ⟶ y₂} {r : x₂ ⟶ x₃} {r' : y₂ ⟶ y₃}
    {W : x₃ ⟶ y₃}
    (n₁ : X ≫ p' ≅ p ≫ Y) (n₂ : Y ≫ q' ≅ q ≫ Z)
    (n₃ : Z ≫ r' ≅ r ≫ W) :
    let n := Bicategory.twoFactorNaturalityIso n₁
      (Bicategory.twoFactorNaturalityIso n₂ n₃)
    let split := H.mapComp p (q ≫ r) ≪≫
      whiskerLeftIso (H.map p) (H.mapComp q r)
    let split' := H.mapComp p' (q' ≫ r') ≪≫
      whiskerLeftIso (H.map p') (H.mapComp q' r')
    (H.mapSquare n).hom ≫ (split.hom ▷ H.map W) =
      (H.map X ◁ split'.hom) ≫
        (Bicategory.twoFactorNaturalityIso (H.mapSquare n₁)
          (Bicategory.twoFactorNaturalityIso
            (H.mapSquare n₂) (H.mapSquare n₃))).hom := by
  dsimp only
  let n₂₃ := Bicategory.twoFactorNaturalityIso n₂ n₃
  have hOuter := map_twoFactorNaturalityIso H n₁ n₂₃
  have hInner := map_twoFactorNaturalityIso H n₂ n₃
  have hId :
      (H.mapSquare n₁).hom ≫ ((Iso.refl (H.map p)).hom ▷ H.map Y) =
        (H.map X ◁ (Iso.refl (H.map p')).hom) ≫ (H.mapSquare n₁).hom := by
    simp
  have hCongr := Bicategory.twoFactorNaturalityIso_congr
    (Iso.refl (H.map p)) (Iso.refl (H.map p'))
    (H.mapComp q r) (H.mapComp q' r')
    (H.mapSquare n₁) (H.mapSquare n₁) (H.mapSquare n₂₃)
    (Bicategory.twoFactorNaturalityIso (H.mapSquare n₂) (H.mapSquare n₃))
    hId hInner
  dsimp only [n₂₃] at hOuter hCongr
  simp only [Bicategory.twoFactorComparisonIso, Iso.trans_hom,
    Iso.refl_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.id_whiskerRight,
    Category.id_comp] at hCongr
  simp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.comp_whiskerRight]
  rw [← Category.assoc, hOuter]
  simp only [Category.assoc]
  rw [hCongr]
  simp only [Bicategory.whiskerLeft_comp, Category.assoc]

universe w₃ v₃ u₃

variable {D : Type u₃} [Bicategory.{w₃, v₃} D]

/-- Mapping a square through a composite pseudofunctor factors through the
nested mapped squares. The orientation keeps the composite on the left. -/
theorem mapSquare_comp
    (F : B ⥤ᵖ C) (G : C ⥤ᵖ D)
    {x y z w : B} {p : x ⟶ y} {q : y ⟶ w} {p' : x ⟶ z} {q' : z ⟶ w}
    (s : p ≫ q ≅ p' ≫ q') :
    (F.comp G).mapSquare s = G.mapSquare (F.mapSquare s) := by
  unfold mapSquare
  apply Iso.ext
  simp only [Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.comp_mapComp_inv_component,
    Pseudofunctor.comp_mapComp_hom_component, Pseudofunctor.comp_map₂',
    map₂Iso_hom, PrelaxFunctor.map₂_comp]
  set_option backward.isDefEq.respectTransparency false in
    simp only [Category.assoc]

end CategoryTheory.Pseudofunctor
