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

public import MathlibExt.CategoryTheory.Bicategory.EndConjugation.CapTransport
public import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality
import MathlibExt.CategoryTheory.Bicategory.Interchange.Normalized
import MathlibExt.CategoryTheory.Bicategory.Normalize.Using
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.CompositorNaturality

/-!
# Mapping complete conjugation through a pseudofunctor

The component compares the full mapped three-factor word with conjugation by
mapEquivalenceViaAdjunction of the original inverse equivalence. Its naturality
and tensor laws retain both weak mapId/mapComp directions and the chosen unit
and counit. Generic mapped-unit compatibility uses the existing CapTransport API.
-/

public section

noncomputable section

namespace CategoryTheory.Bicategory.EndConjugation

open CategoryTheory Category Bicategory Pseudofunctor MonoidalCategory

universe w₁ v₁ u₁

/-- Reverse-chain projection of the conjugation tensor Iso. -/
theorem conjugationMuIso_inv
    {B : Type u₁} [Bicategory.{w₁, v₁} B]
    {a b : B} (e : a ≌ b) (X Y : EndMonoidal a) :
    (Bicategory.EndConjugation.conjugationMuIso e X Y).inv =
      e.inv ◁ (Bicategory.associator X Y e.hom).hom ≫
      e.inv ◁ X ◁ (Bicategory.leftUnitor (Y ≫ e.hom)).inv ≫
      e.inv ◁ X ◁ (e.unit.hom ▷ (Y ≫ e.hom)) ≫
      e.inv ◁ X ◁
        (Bicategory.associator e.hom e.inv (Y ≫ e.hom)).hom ≫
      e.inv ◁
        (Bicategory.associator X e.hom (e.inv ≫ Y ≫ e.hom)).inv ≫
      (Bicategory.associator e.inv (X ≫ e.hom)
        (e.inv ≫ Y ≫ e.hom)).inv := by
  unfold Bicategory.EndConjugation.conjugationMuIso
  dsimp
  have hLast :
      ((e.inv ◁ᵢ X ◁ᵢ Bicategory.leftUnitor (Y ≫ e.hom)) ≪≫
        (e.inv ◁ᵢ (Bicategory.associator X Y e.hom).symm)).inv =
        e.inv ◁ (Bicategory.associator X Y e.hom).hom ≫
          e.inv ◁ X ◁ (Bicategory.leftUnitor (Y ≫ e.hom)).inv := by
    rfl
  have hReplace := congrArg
    (fun k =>
      ((((k ≫
          (e.inv ◁ᵢ X ◁ᵢ e.unit.symm ▷ᵢ (Y ≫ e.hom)).inv) ≫
        (e.inv ◁ᵢ X ◁ᵢ
          (Bicategory.associator e.hom e.inv (Y ≫ e.hom)).symm).inv) ≫
        (e.inv ◁ᵢ
          Bicategory.associator X e.hom (e.inv ≫ Y ≫ e.hom)).inv) ≫
        (Bicategory.associator e.inv (X ≫ e.hom)
          (e.inv ≫ Y ≫ e.hom)).inv))
    hLast
  refine hReplace.trans ?_
  simp only [Iso.symm_inv,
    Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_inv,
    Category.assoc]

/-- Tensor naturality of a pseudofunctor end-map compositor. -/
theorem mapComp_inv_map₂_tensor_mapComp
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a : B}
    {X X' Y Y' : a ⟶ a} (Γ : X ⟶ X') (Δ : Y ⟶ Y') :
    (P.mapComp X Y).inv ≫
        (P.map₂ (Γ ⊗ₘ Δ) ≫ (P.mapComp X' Y').hom) =
      P.map₂ Γ ⊗ₘ P.map₂ Δ := by
  have h := P.mapComp_naturality_both Γ Δ
  change P.map₂ (Γ ⊗ₘ Δ) ≫ (P.mapComp X' Y').hom =
    (P.mapComp X Y).hom ≫ (P.map₂ Γ ⊗ₘ P.map₂ Δ) at h
  rw [h]
  exact Iso.inv_hom_id_assoc (P.mapComp X Y) _

/-- Map the inverse of an equivalence through its actual adjunction. -/
noncomputable abbrev mappedInverseEquivalence
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) :
    P.obj b ≌ P.obj a :=
  P.mapEquivalenceViaAdjunction e.symm

/-- Split a mapped conjugation object into three mapped factors. -/
@[expose]
noncomputable def mapConjugationObjIso
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X : a ⟶ a) :
    let em := mappedInverseEquivalence P e
    let Jm := Bicategory.EndConjugation.invConjugationFunctor em
    P.map ((Bicategory.EndConjugation.conjugationFunctor e).obj X) ≅
      Jm.obj (P.map X) :=
  (P.mapComp e.inv (X ≫ e.hom)) ≪≫
    Bicategory.whiskerLeftIso (P.map e.inv)
      (P.mapComp X e.hom)

/-- Tensor Iso before splitting mapped conjugation objects. -/
@[expose]
noncomputable def mapConjugationSourceTensorIso
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    P.map ((Bicategory.EndConjugation.conjugationFunctor e).obj X) ≫
        P.map ((Bicategory.EndConjugation.conjugationFunctor e).obj Y) ≅
      P.map ((Bicategory.EndConjugation.conjugationFunctor e).obj (X ≫ Y)) :=
  (P.mapComp
      ((Bicategory.EndConjugation.conjugationFunctor e).obj X)
      ((Bicategory.EndConjugation.conjugationFunctor e).obj Y)).symm ≪≫
    P.map₂Iso
      (Bicategory.EndConjugation.conjugationMuIso e X Y)

/-- Tensor Iso after splitting mapped conjugation objects. -/
@[expose]
noncomputable def mappedConjugationTargetTensorIso
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    let em := mappedInverseEquivalence P e
    let Jm := Bicategory.EndConjugation.invConjugationFunctor em
    Jm.obj (P.map X) ⊗ Jm.obj (P.map Y) ≅
      Jm.obj (P.map (X ≫ Y)) :=
  let em := mappedInverseEquivalence P e
  let Jm := Bicategory.EndConjugation.invConjugationFunctor em
  Bicategory.EndConjugation.conjugationMuIso em.symm
      (P.map X) (P.map Y) ≪≫
    Jm.mapIso (P.mapComp X Y).symm

/-- Counit of the adjunction-exact mapped inverse equivalence. -/
private theorem mappedInverseEquivalence_counit_hom
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) :
    (mappedInverseEquivalence P e).counit.hom =
      (P.mapComp e.hom e.inv).inv ≫
        (P.map₂ e.unit.inv ≫ (P.mapId a).hom) := by
  dsimp only [mappedInverseEquivalence]
  rw [Pseudofunctor.mapEquivalenceViaAdjunction_counit]
  simp only [Iso.trans_hom, Iso.symm_hom,
    Pseudofunctor.map₂Iso_hom',
    Bicategory.Equivalence.symm_inv,
    Bicategory.Equivalence.symm_hom,
    Bicategory.Equivalence.symm_counit]
  rfl

@[simp] private theorem mappedInverseEquivalence_hom
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) :
    (mappedInverseEquivalence P e).hom = P.map e.inv := by
  simp [mappedInverseEquivalence]

@[simp] private theorem mappedInverseEquivalence_inv
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) :
    (mappedInverseEquivalence P e).inv = P.map e.hom := by
  simp [mappedInverseEquivalence]

/-- Hom projection of the mapped conjugation object split. -/
theorem mapConjugationObjIso_hom
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X : a ⟶ a) :
    (mapConjugationObjIso P e X).hom =
      (P.mapComp e.inv (X ≫ e.hom)).hom ≫
        (P.map e.inv ◁ (P.mapComp X e.hom).hom) := by
  rfl

/-- Hom projection of the source mapped-conjugation tensor Iso. -/
theorem mapConjugationSourceTensorIso_hom
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    (mapConjugationSourceTensorIso P e X Y).hom =
      (P.mapComp
        ((Bicategory.EndConjugation.conjugationFunctor e).obj X)
        ((Bicategory.EndConjugation.conjugationFunctor e).obj Y)).inv ≫
        P.map₂
          (Bicategory.EndConjugation.conjugationMuIso e X Y).hom := by
  rfl

/-- Hom projection of the target mapped-conjugation tensor Iso. -/
theorem mappedConjugationTargetTensorIso_hom
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    let em := mappedInverseEquivalence P e
    let Jm := Bicategory.EndConjugation.invConjugationFunctor em
    (mappedConjugationTargetTensorIso P e X Y).hom =
      (Bicategory.EndConjugation.conjugationMuIso em.symm
        (P.map X) (P.map Y)).hom ≫
        Jm.map (P.mapComp X Y).inv := by
  rfl

/-- Bundled initial structural block of a conjugation tensorator. -/
@[expose]
def mapConjugationSourceEnterIso
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    (Bicategory.EndConjugation.conjugationFunctor e).obj X ≫
        (Bicategory.EndConjugation.conjugationFunctor e).obj Y ≅
      e.inv ≫ (X ≫ ((e.hom ≫ e.inv) ≫ (Y ≫ e.hom))) :=
  Bicategory.associator e.inv (X ≫ e.hom)
      (e.inv ≫ Y ≫ e.hom) ≪≫
    Bicategory.whiskerLeftIso e.inv
      (Bicategory.associator X e.hom
        (e.inv ≫ Y ≫ e.hom)) ≪≫
    Bicategory.whiskerLeftIso e.inv
      (Bicategory.whiskerLeftIso X
        (Bicategory.associator e.hom e.inv
          (Y ≫ e.hom)).symm)

/-- Hom projection of the bundled structural entry. -/
theorem mapConjugationSourceEnterIso_hom
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    (mapConjugationSourceEnterIso e X Y).hom =
      CapTransport.mapConjugationSourceEnter e X Y := by
  rfl

/-- Bundled structural exit block of a conjugation tensorator. -/
@[expose]
def mapConjugationSourceExitIso
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    e.inv ≫ (X ≫ ((𝟙 a) ≫ (Y ≫ e.hom))) ≅
      (Bicategory.EndConjugation.conjugationFunctor e).obj (X ≫ Y) :=
  Bicategory.whiskerLeftIso e.inv
      (Bicategory.whiskerLeftIso X
        (Bicategory.leftUnitor (Y ≫ e.hom))) ≪≫
    Bicategory.whiskerLeftIso e.inv
      (Bicategory.associator X Y e.hom).symm

/-- Hom projection of the bundled structural exit. -/
theorem mapConjugationSourceExitIso_hom
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    (mapConjugationSourceExitIso e X Y).hom =
      CapTransport.mapConjugationSourceExit e X Y := by
  rfl

/-- Three-block projection of the source conjugation tensorator. -/
theorem conjugationMuIso_hom_three
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    (Bicategory.EndConjugation.conjugationMuIso e X Y).hom =
      CapTransport.mapConjugationSourceEnter e X Y ≫
        (CapTransport.mapConjugationSourceUnit e X Y ≫
          CapTransport.mapConjugationSourceExit e X Y) := by
  rw [Bicategory.EndConjugation.conjugationMuIso_hom]
  simp only [CapTransport.mapConjugationSourceEnter,
    CapTransport.mapConjugationSourceUnit, CapTransport.mapConjugationSourceExit,
    Bicategory.EndConjugation.CapTransport.mapConjugationSourceEnter,
    Bicategory.EndConjugation.CapTransport.mapConjugationSourceUnit,
    Bicategory.EndConjugation.CapTransport.mapConjugationSourceExit,
    Bicategory.EndConjugation.CapTransport.invConjugationMuEnter,
    Bicategory.EndConjugation.CapTransport.invConjugationMuCounit,
    Bicategory.EndConjugation.CapTransport.invConjugationMuExit,
    Bicategory.EndConjugation.CapTransport.mixedInvConjugationEnterIso,
    Bicategory.EndConjugation.CapTransport.mixedInvConjugationCounitIso,
    Bicategory.EndConjugation.CapTransport.mixedInvConjugationExitIso,
    Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.Equivalence.symm]
  bicat_normalize

/-- Structural exit block in the inverse conjugation tensorator. -/
@[expose]
def mapConjugationSourceExitInv
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    (Bicategory.EndConjugation.conjugationFunctor e).obj (X ≫ Y) ⟶
      e.inv ≫ (X ≫ ((𝟙 a) ≫ (Y ≫ e.hom))) :=
  e.inv ◁ (Bicategory.associator X Y e.hom).hom ≫
    e.inv ◁ X ◁ (Bicategory.leftUnitor (Y ≫ e.hom)).inv

/-- Inverse projection of the bundled structural exit. -/
theorem mapConjugationSourceExitIso_inv
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    (mapConjugationSourceExitIso e X Y).inv =
      mapConjugationSourceExitInv e X Y := by
  rfl

/-- Unit-insertion block in the inverse conjugation tensorator. -/
@[expose]
def mapConjugationSourceUnitInv
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    e.inv ≫ (X ≫ ((𝟙 a) ≫ (Y ≫ e.hom))) ⟶
      e.inv ≫ (X ≫ ((e.hom ≫ e.inv) ≫ (Y ≫ e.hom))) :=
  e.inv ◁ X ◁ (e.unit.hom ▷ (Y ≫ e.hom))

/-- Bundled conjugation-unit block. -/
@[expose]
def mapConjugationSourceUnitIso
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    e.inv ≫ (X ≫ ((e.hom ≫ e.inv) ≫ (Y ≫ e.hom))) ≅
      e.inv ≫ (X ≫ ((𝟙 a) ≫ (Y ≫ e.hom))) :=
  Bicategory.whiskerLeftIso e.inv
    (Bicategory.whiskerLeftIso X
      (Bicategory.whiskerRightIso e.unit.symm (Y ≫ e.hom)))

theorem mapConjugationSourceUnitIso_hom
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    (mapConjugationSourceUnitIso e X Y).hom =
      CapTransport.mapConjugationSourceUnit e X Y := by
  rfl

theorem mapConjugationSourceUnitIso_inv
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    (mapConjugationSourceUnitIso e X Y).inv =
      mapConjugationSourceUnitInv e X Y := by
  rfl

/-- Structural entry block in the inverse conjugation tensorator. -/
@[expose]
def mapConjugationSourceEnterInv
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    e.inv ≫ (X ≫ ((e.hom ≫ e.inv) ≫ (Y ≫ e.hom))) ⟶
      (Bicategory.EndConjugation.conjugationFunctor e).obj X ≫
        (Bicategory.EndConjugation.conjugationFunctor e).obj Y :=
  e.inv ◁ X ◁
      (Bicategory.associator e.hom e.inv (Y ≫ e.hom)).hom ≫
    e.inv ◁
      (Bicategory.associator X e.hom
        (e.inv ≫ Y ≫ e.hom)).inv ≫
    (Bicategory.associator e.inv (X ≫ e.hom)
      (e.inv ≫ Y ≫ e.hom)).inv

/-- Inverse projection of the bundled structural entry. -/
theorem mapConjugationSourceEnterIso_inv
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    (mapConjugationSourceEnterIso e X Y).inv =
      mapConjugationSourceEnterInv e X Y := by
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
    unfold mapConjugationSourceEnterIso
      mapConjugationSourceEnterInv
    simp only [Iso.trans_inv, Iso.symm_inv,
      Bicategory.whiskerLeftIso_inv, Category.assoc]

/-- Three-block projection of the inverse conjugation tensorator. -/
theorem conjugationMuIso_inv_three
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    (Bicategory.EndConjugation.conjugationMuIso e X Y).inv =
      mapConjugationSourceExitInv e X Y ≫
        (mapConjugationSourceUnitInv e X Y ≫
          mapConjugationSourceEnterInv e X Y) := by
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
    simpa only [mapConjugationSourceExitInv,
      mapConjugationSourceUnitInv, mapConjugationSourceEnterInv,
      Category.assoc] using conjugationMuIso_inv e X Y

/-- Whole-Iso three-block factorization of a conjugation tensorator. -/
private theorem conjugationMuIso_eq_three
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    Bicategory.EndConjugation.conjugationMuIso e X Y =
      mapConjugationSourceEnterIso e X Y ≪≫
        (mapConjugationSourceUnitIso e X Y ≪≫
          mapConjugationSourceExitIso e X Y) := by
  apply Iso.ext
  simp only [Iso.trans_hom,
    mapConjugationSourceEnterIso_hom,
    mapConjugationSourceUnitIso_hom,
    mapConjugationSourceExitIso_hom]
  exact conjugationMuIso_hom_three e X Y

/-- A complete inverse-conjugation word splits around the two source-unit
blocks of its tensorators. -/
theorem comparisonConjugationWordIso_factor_sourceUnit
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) {U V U' V' : b ⟶ b}
    (φ : U ≫ V ≅ U' ≫ V') :
    let J := Bicategory.EndConjugation.invConjugationFunctor e
    EndConjugation.conjugationWordIso e U V U' V' φ =
      mapConjugationSourceEnterIso e.symm U V ≪≫
        (mapConjugationSourceUnitIso e.symm U V ≪≫
          ((mapConjugationSourceExitIso e.symm U V ≪≫
              J.mapIso φ ≪≫
              (mapConjugationSourceExitIso e.symm U' V').symm) ≪≫
            (mapConjugationSourceUnitIso e.symm U' V').symm)) ≪≫
        (mapConjugationSourceEnterIso e.symm U' V').symm := by
  dsimp only
  apply Iso.ext
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
    simp only [Bicategory.EndConjugation.conjugationWordIso,
      Iso.trans_hom, Iso.symm_hom,
      conjugationMuIso_hom_three, conjugationMuIso_inv_three,
      mapConjugationSourceEnterIso_hom,
      mapConjugationSourceUnitIso_hom,
      mapConjugationSourceExitIso_hom,
      mapConjugationSourceEnterIso_inv,
      mapConjugationSourceUnitIso_inv,
      mapConjugationSourceExitIso_inv, Category.assoc]

/-- Initial structural block of the target mapped conjugation tensorator. -/
private def mapConjugationTargetEnter
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    (P.map e.inv ≫ (P.map X ≫ P.map e.hom)) ≫
        (P.map e.inv ≫ (P.map Y ≫ P.map e.hom)) ⟶
      P.map e.inv ≫
        (P.map X ≫
          ((P.map e.hom ≫ P.map e.inv) ≫
            (P.map Y ≫ P.map e.hom))) :=
  (Bicategory.associator (P.map e.inv)
      (P.map X ≫ P.map e.hom)
      (P.map e.inv ≫ P.map Y ≫ P.map e.hom)).hom ≫
    P.map e.inv ◁
      (Bicategory.associator (P.map X) (P.map e.hom)
        (P.map e.inv ≫ P.map Y ≫ P.map e.hom)).hom ≫
    P.map e.inv ◁ P.map X ◁
      (Bicategory.associator (P.map e.hom) (P.map e.inv)
        (P.map Y ≫ P.map e.hom)).inv

/-- Final structural block of the target mapped conjugation tensorator. -/
private def mapConjugationTargetExit
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    P.map e.inv ≫
        (P.map X ≫
          ((𝟙 (P.obj a)) ≫ (P.map Y ≫ P.map e.hom))) ⟶
      P.map e.inv ≫ (P.map (X ≫ Y) ≫ P.map e.hom) :=
  P.map e.inv ◁ P.map X ◁
      (Bicategory.leftUnitor (P.map Y ≫ P.map e.hom)).hom ≫
    P.map e.inv ◁
      (Bicategory.associator (P.map X) (P.map Y)
        (P.map e.hom)).inv ≫
    P.map e.inv ◁ ((P.mapComp X Y).inv ▷ P.map e.hom)

/-- Three-block projection of the target mapped conjugation tensorator. -/
private theorem mappedConjugationTargetTensorIso_hom_three
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    (mappedConjugationTargetTensorIso P e X Y).hom =
      mapConjugationTargetEnter P e X Y ≫
        CapTransport.mapConjugationTargetUnit P e X Y ≫
        mapConjugationTargetExit P e X Y := by
  rw [mappedConjugationTargetTensorIso_hom, conjugationMuIso_hom]
  simp only [Bicategory.Equivalence.symm_hom, Bicategory.Equivalence.symm_inv,
    Bicategory.Equivalence.symm_unit, Iso.symm_inv]
  rw [mappedInverseEquivalence_counit_hom]
  dsimp only [mappedInverseEquivalence]
  simp only [Pseudofunctor.mapEquivalenceViaAdjunction_hom,
    Pseudofunctor.mapEquivalenceViaAdjunction_inv,
    Bicategory.Equivalence.symm_hom,
    Bicategory.Equivalence.symm_inv,
    Bicategory.EndConjugation.invConjugationFunctor_map,
    mapConjugationTargetEnter, CapTransport.mapConjugationTargetUnit,
    Bicategory.EndConjugation.CapTransport.mapConjugationTargetUnit,
    mapConjugationTargetExit]
  bicat_normalize

/-- Inverse projection of the mapped conjugation object split. -/
private theorem mapConjugationObjIso_inv
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X : a ⟶ a) :
    (mapConjugationObjIso P e X).inv =
      P.map e.inv ◁ (P.mapComp X e.hom).inv ≫
        (P.mapComp e.inv (X ≫ e.hom)).inv := by
  rfl

/-- First associator cell in the source-entry block. -/
private def mapConjugationSourceEnterFirst
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    (e.inv ≫ (X ≫ e.hom)) ≫ (e.inv ≫ (Y ≫ e.hom)) ⟶
      e.inv ≫ ((X ≫ e.hom) ≫ (e.inv ≫ (Y ≫ e.hom))) :=
  (Bicategory.associator e.inv (X ≫ e.hom)
    (e.inv ≫ Y ≫ e.hom)).hom

/-- Second associator cell in the source-entry block. -/
private def mapConjugationSourceEnterSecond
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    e.inv ≫ ((X ≫ e.hom) ≫ (e.inv ≫ (Y ≫ e.hom))) ⟶
      e.inv ≫ (X ≫ (e.hom ≫ (e.inv ≫ (Y ≫ e.hom)))) :=
  e.inv ◁ (Bicategory.associator X e.hom
    (e.inv ≫ Y ≫ e.hom)).hom

/-- Third associator cell in the source-entry block. -/
private def mapConjugationSourceEnterThird
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    e.inv ≫ (X ≫ (e.hom ≫ (e.inv ≫ (Y ≫ e.hom)))) ⟶
      e.inv ≫ (X ≫ ((e.hom ≫ e.inv) ≫ (Y ≫ e.hom))) :=
  e.inv ◁ X ◁
    (Bicategory.associator e.hom e.inv (Y ≫ e.hom)).inv

/-- Three-cell projection of the source-entry block. -/
private theorem mapConjugationSourceEnter_three
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    CapTransport.mapConjugationSourceEnter e X Y =
      mapConjugationSourceEnterFirst e X Y ≫
        mapConjugationSourceEnterSecond e X Y ≫
        mapConjugationSourceEnterThird e X Y := by
  rfl

/-- Map projection of the source-entry three-cell word. -/
private theorem mapConjugationSourceEnter_map₂_three
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    P.map₂ (CapTransport.mapConjugationSourceEnter e X Y) =
      P.map₂ (mapConjugationSourceEnterFirst e X Y) ≫
        P.map₂ (mapConjugationSourceEnterSecond e X Y) ≫
        P.map₂ (mapConjugationSourceEnterThird e X Y) := by
  let s1 := mapConjugationSourceEnterFirst e X Y
  let s2 := mapConjugationSourceEnterSecond e X Y
  let s3 := mapConjugationSourceEnterThird e X Y
  have h0 := congrArg (fun k => P.map₂ k)
    (mapConjugationSourceEnter_three e X Y)
  have h1 := P.toPrelaxFunctor.map₂_comp s1 s2
  have h2 := P.toPrelaxFunctor.map₂_comp (s1 ≫ s2) s3
  calc
    _ = P.map₂ (s1 ≫ (s2 ≫ s3)) := by
      simpa only [s1, s2, s3,
        Bicategory.EndConjugation.conjugationFunctor_obj] using h0
    _ = P.map₂ ((s1 ≫ s2) ≫ s3) :=
      congrArg (fun k => P.map₂ k) (Category.assoc s1 s2 s3).symm
    _ = P.map₂ (s1 ≫ s2) ≫ P.map₂ s3 := h2
    _ = (P.map₂ s1 ≫ P.map₂ s2) ≫ P.map₂ s3 :=
      congrArg (fun k => k ≫ P.map₂ s3) h1
    _ = _ := by
      dsimp only [s1, s2, s3]
      rw [Category.assoc]

/-- Literal-endpoint spelling of the mapped conjugation object split. -/
private noncomputable def mapConjugationObjLiteralIso
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X : a ⟶ a) :
    P.map (e.inv ≫ (X ≫ e.hom)) ≅
      P.map e.inv ≫ (P.map X ≫ P.map e.hom) :=
  P.mapComp e.inv (X ≫ e.hom) ≪≫
    Bicategory.whiskerLeftIso (P.map e.inv) (P.mapComp X e.hom)

private theorem mapConjugationObjLiteralIso_hom
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X : a ⟶ a) :
    (mapConjugationObjLiteralIso P e X).hom =
      (P.mapComp e.inv (X ≫ e.hom)).hom ≫
        (P.map e.inv ◁ (P.mapComp X e.hom).hom) := by
  rfl

private theorem mapConjugationObjLiteralIso_inv
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X : a ⟶ a) :
    (mapConjugationObjLiteralIso P e X).inv =
      (P.map e.inv ◁ (P.mapComp X e.hom).inv) ≫
        (P.mapComp e.inv (X ≫ e.hom)).inv := by
  rfl

/-- Split tree before the first mapped source-entry cell. -/
private noncomputable def mapConjugationEnterSplit0
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    P.map ((e.inv ≫ (X ≫ e.hom)) ≫
        (e.inv ≫ (Y ≫ e.hom))) ≅
      (P.map e.inv ≫ (P.map X ≫ P.map e.hom)) ≫
        (P.map e.inv ≫ (P.map Y ≫ P.map e.hom)) := by
  let SX := mapConjugationObjLiteralIso P e X
  let SY := mapConjugationObjLiteralIso P e Y
  exact P.mapComp (e.inv ≫ (X ≫ e.hom))
      (e.inv ≫ (Y ≫ e.hom)) ≪≫
    twoFactorComparisonIso SX SY

/-- Split tree between the first and second mapped source-entry cells. -/
private noncomputable def mapConjugationEnterSplit1
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    P.map (e.inv ≫
        ((X ≫ e.hom) ≫ (e.inv ≫ (Y ≫ e.hom)))) ≅
      P.map e.inv ≫
        ((P.map X ≫ P.map e.hom) ≫
          (P.map e.inv ≫ (P.map Y ≫ P.map e.hom))) := by
  let SY := mapConjugationObjLiteralIso P e Y
  exact P.mapComp e.inv
      ((X ≫ e.hom) ≫ (e.inv ≫ (Y ≫ e.hom))) ≪≫
    Bicategory.whiskerLeftIso (P.map e.inv)
      (P.mapComp (X ≫ e.hom) (e.inv ≫ (Y ≫ e.hom)) ≪≫
        twoFactorComparisonIso (P.mapComp X e.hom) SY)

/-- Split tree between the second and third mapped source-entry cells. -/
private noncomputable def mapConjugationEnterSplit2
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    P.map (e.inv ≫
        (X ≫ (e.hom ≫ (e.inv ≫ (Y ≫ e.hom))))) ≅
      P.map e.inv ≫
        (P.map X ≫
          (P.map e.hom ≫
            (P.map e.inv ≫ (P.map Y ≫ P.map e.hom)))) := by
  let SY := mapConjugationObjLiteralIso P e Y
  exact P.mapComp e.inv
      (X ≫ (e.hom ≫ (e.inv ≫ (Y ≫ e.hom)))) ≪≫
    Bicategory.whiskerLeftIso (P.map e.inv)
      (P.mapComp X (e.hom ≫ (e.inv ≫ (Y ≫ e.hom))) ≪≫
        Bicategory.whiskerLeftIso (P.map X)
          (P.mapComp e.hom (e.inv ≫ (Y ≫ e.hom)) ≪≫
            Bicategory.whiskerLeftIso (P.map e.hom) SY))

/-- Inverse projection of the first source-entry split tree. -/
private theorem mapConjugationEnterSplit0_inv_projection
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    (mapConjugationEnterSplit0 P e X Y).inv =
      (twoFactorComparisonIso
        (mapConjugationObjLiteralIso P e X)
        (mapConjugationObjLiteralIso P e Y)).inv ≫
      (P.mapComp (e.inv ≫ (X ≫ e.hom))
        (e.inv ≫ (Y ≫ e.hom))).inv := by
  rfl

/-- First associator cell in the target-entry block. -/
private def mapConjugationTargetEnterFirst
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    (P.map e.inv ≫ (P.map X ≫ P.map e.hom)) ≫
        (P.map e.inv ≫ (P.map Y ≫ P.map e.hom)) ⟶
      P.map e.inv ≫
        ((P.map X ≫ P.map e.hom) ≫
          (P.map e.inv ≫ (P.map Y ≫ P.map e.hom))) :=
  (Bicategory.associator (P.map e.inv)
    (P.map X ≫ P.map e.hom)
    (P.map e.inv ≫ P.map Y ≫ P.map e.hom)).hom

/-- Second associator cell in the target-entry block. -/
private def mapConjugationTargetEnterSecond
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    P.map e.inv ≫
        ((P.map X ≫ P.map e.hom) ≫
          (P.map e.inv ≫ (P.map Y ≫ P.map e.hom))) ⟶
      P.map e.inv ≫
        (P.map X ≫
          (P.map e.hom ≫
            (P.map e.inv ≫ (P.map Y ≫ P.map e.hom)))) :=
  P.map e.inv ◁
    (Bicategory.associator (P.map X) (P.map e.hom)
      (P.map e.inv ≫ P.map Y ≫ P.map e.hom)).hom

/-- Third associator cell in the target-entry block. -/
private def mapConjugationTargetEnterThird
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    P.map e.inv ≫
        (P.map X ≫
          (P.map e.hom ≫
            (P.map e.inv ≫ (P.map Y ≫ P.map e.hom)))) ⟶
      P.map e.inv ≫
        (P.map X ≫
          ((P.map e.hom ≫ P.map e.inv) ≫
            (P.map Y ≫ P.map e.hom))) :=
  P.map e.inv ◁ P.map X ◁
    (Bicategory.associator (P.map e.hom) (P.map e.inv)
      (P.map Y ≫ P.map e.hom)).inv

/-- Three-cell projection of the target-entry block. -/
private theorem mapConjugationTargetEnter_three
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    mapConjugationTargetEnter P e X Y =
      mapConjugationTargetEnterFirst P e X Y ≫
        mapConjugationTargetEnterSecond P e X Y ≫
        mapConjugationTargetEnterThird P e X Y := by
  rfl

/-- First one-cell source-entry square. -/
private theorem mapConjugationMuIso_core_enter_first
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    (mapConjugationEnterSplit0 P e X Y).inv ≫
        P.map₂ (mapConjugationSourceEnterFirst e X Y) ≫
        (mapConjugationEnterSplit1 P e X Y).hom =
      mapConjugationTargetEnterFirst P e X Y := by
  rw [mapConjugationEnterSplit0_inv_projection]
  simp only [mapConjugationEnterSplit1,
    mapConjugationSourceEnterFirst,
    mapConjugationTargetEnterFirst,
    twoFactorComparisonIso_inv, twoFactorComparisonIso_hom,
    mapConjugationObjLiteralIso_hom,
    mapConjugationObjLiteralIso_inv,
    Iso.trans_hom,
    Bicategory.whiskerLeftIso_hom,
    Pseudofunctor.map₂_associator,
    Category.assoc, Iso.inv_hom_id_assoc]
  bicat_normalize

/-- Second one-cell source-entry square. -/
private theorem mapConjugationMuIso_core_enter_second
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    (mapConjugationEnterSplit1 P e X Y).inv ≫
        P.map₂ (mapConjugationSourceEnterSecond e X Y) ≫
        (mapConjugationEnterSplit2 P e X Y).hom =
      mapConjugationTargetEnterSecond P e X Y := by
  simp only [mapConjugationEnterSplit1,
    mapConjugationEnterSplit2,
    mapConjugationSourceEnterSecond,
    mapConjugationTargetEnterSecond,
    twoFactorComparisonIso_inv,
    mapConjugationObjLiteralIso_hom,
    mapConjugationObjLiteralIso_inv,
    Iso.trans_hom, Iso.trans_inv,
    Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerLeftIso_inv,
    Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_associator,
    Category.assoc, Iso.inv_hom_id_assoc]
  bicat_normalize

/-- Third one-cell source-entry square. -/
private theorem mapConjugationMuIso_core_enter_third
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    (mapConjugationEnterSplit2 P e X Y).inv ≫
        P.map₂ (mapConjugationSourceEnterThird e X Y) ≫
        (CapTransport.mapConjugationUnitDomainIso P e X Y).hom =
      mapConjugationTargetEnterThird P e X Y := by
  simp only [mapConjugationEnterSplit2,
    CapTransport.mapConjugationUnitDomainIso,
    Bicategory.EndConjugation.CapTransport.mapConjugationUnitDomainIso,
    mapConjugationSourceEnterThird,
    mapConjugationTargetEnterThird,
    mapConjugationObjLiteralIso_inv,
    Iso.trans_hom, Iso.trans_inv,
    Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_inv,
    Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_associator_inv,
    Category.assoc, Iso.inv_hom_id_assoc]
  bicat_normalize

/-- Boundary projection before the first source-entry square. -/
private theorem mapConjugationEnterSplit0_inv
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    ((mapConjugationObjIso P e X).inv ⊗ₘ
        (mapConjugationObjIso P e Y).inv) ≫
      (P.mapComp
        ((Bicategory.EndConjugation.conjugationFunctor e).obj X)
        ((Bicategory.EndConjugation.conjugationFunctor e).obj Y)).inv =
      (mapConjugationEnterSplit0 P e X Y).inv := by
  rw [← MonoidalCategory.tensorIso_inv, Bicategory.tensorIso_eq_twoFactorComparisonIso]
  simp only [mapConjugationEnterSplit0,
    twoFactorComparisonIso_inv,
    mapConjugationObjIso_inv,
    mapConjugationObjLiteralIso_inv,
    Iso.trans_inv,
    Category.assoc]
  dsimp only [Bicategory.EndConjugation.invConjugationFunctor_obj,
    Bicategory.EndConjugation.conjugationFunctor_obj,
    mappedInverseEquivalence,
    Pseudofunctor.mapEquivalenceViaAdjunction_hom,
    Pseudofunctor.mapEquivalenceViaAdjunction_inv,
    Bicategory.Equivalence.symm_hom,
    Bicategory.Equivalence.symm_inv]

/-- Structural compatibility before the mapped conjugation unit cell. -/
private theorem mapConjugationMuIso_core_enter
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    ((mapConjugationObjIso P e X).inv ⊗ₘ
        (mapConjugationObjIso P e Y).inv) ≫
        (P.mapComp
          ((Bicategory.EndConjugation.conjugationFunctor e).obj X)
          ((Bicategory.EndConjugation.conjugationFunctor e).obj Y)).inv ≫
        P.map₂ (CapTransport.mapConjugationSourceEnter e X Y) ≫
        (CapTransport.mapConjugationUnitDomainIso P e X Y).hom =
      mapConjugationTargetEnter P e X Y := by
  dsimp only [Bicategory.EndConjugation.invConjugationFunctor_obj,
    mappedInverseEquivalence,
    Pseudofunctor.mapEquivalenceViaAdjunction_hom,
    Pseudofunctor.mapEquivalenceViaAdjunction_inv,
    Bicategory.Equivalence.symm_hom,
    Bicategory.Equivalence.symm_inv]
  let t := (mapConjugationObjIso P e X).inv ⊗ₘ
    (mapConjugationObjIso P e Y).inv
  let c := (P.mapComp
    ((Bicategory.EndConjugation.conjugationFunctor e).obj X)
    ((Bicategory.EndConjugation.conjugationFunctor e).obj Y)).inv
  let q := P.map₂ (CapTransport.mapConjugationSourceEnter e X Y)
  let r := (CapTransport.mapConjugationUnitDomainIso P e X Y).hom
  let E0 := mapConjugationEnterSplit0 P e X Y
  let E1 := mapConjugationEnterSplit1 P e X Y
  let E2 := mapConjugationEnterSplit2 P e X Y
  have h0 : t ≫ c = E0.inv := by
    dsimp only [t, c, E0]
    exact mapConjugationEnterSplit0_inv P e X Y
  have h1 := mapConjugationMuIso_core_enter_first P e X Y
  have h2 := mapConjugationMuIso_core_enter_second P e X Y
  have h3 := mapConjugationMuIso_core_enter_third P e X Y
  change t ≫ c ≫ q ≫ r = _
  rw [reassoc_of% h0]
  dsimp only [q, r]
  rw [mapConjugationSourceEnter_map₂_three,
    mapConjugationTargetEnter_three]
  calc
    _ = (E0.inv ≫
          P.map₂ (mapConjugationSourceEnterFirst e X Y) ≫ E1.hom) ≫
        (E1.inv ≫
          P.map₂ (mapConjugationSourceEnterSecond e X Y) ≫ E2.hom) ≫
        (E2.inv ≫
          P.map₂ (mapConjugationSourceEnterThird e X Y) ≫
            (CapTransport.mapConjugationUnitDomainIso P e X Y).hom) := by
      simp only [Category.assoc,
        Iso.hom_inv_id_assoc]
      bicat_normalize
    _ = _ := by
      dsimp only [t, c, q, r, E0, E1, E2]
      rw [h1, h2, h3]

/-- First cell in the source-exit block. -/
private def mapConjugationSourceExitFirst
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    e.inv ≫ (X ≫ ((𝟙 a) ≫ (Y ≫ e.hom))) ⟶
      e.inv ≫ (X ≫ (Y ≫ e.hom)) :=
  e.inv ◁ X ◁ (Bicategory.leftUnitor (Y ≫ e.hom)).hom

/-- Second cell in the source-exit block. -/
private def mapConjugationSourceExitSecond
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    e.inv ≫ (X ≫ (Y ≫ e.hom)) ⟶
      e.inv ≫ ((X ≫ Y) ≫ e.hom) :=
  e.inv ◁ (Bicategory.associator X Y e.hom).inv

/-- Two-cell projection of the source-exit block. -/
private theorem mapConjugationSourceExit_two
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    CapTransport.mapConjugationSourceExit e X Y =
      mapConjugationSourceExitFirst e X Y ≫
        mapConjugationSourceExitSecond e X Y := by
  rfl

/-- Map projection of the source-exit two-cell word. -/
private theorem mapConjugationSourceExit_map₂_two
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    P.map₂ (CapTransport.mapConjugationSourceExit e X Y) =
      P.map₂ (mapConjugationSourceExitFirst e X Y) ≫
        P.map₂ (mapConjugationSourceExitSecond e X Y) := by
  let s1 := mapConjugationSourceExitFirst e X Y
  let s2 := mapConjugationSourceExitSecond e X Y
  have h0 := congrArg (fun k => P.map₂ k)
    (mapConjugationSourceExit_two e X Y)
  have h1 := P.toPrelaxFunctor.map₂_comp s1 s2
  calc
    _ = P.map₂ (s1 ≫ s2) := by
      simpa only [s1, s2,
        Bicategory.EndConjugation.conjugationFunctor_obj] using h0
    _ = _ := h1

/-- Split tree between the two mapped source-exit cells. -/
private noncomputable def mapConjugationExitSplit1
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    P.map (e.inv ≫ (X ≫ (Y ≫ e.hom))) ≅
      P.map e.inv ≫
        (P.map X ≫ (P.map Y ≫ P.map e.hom)) :=
  P.mapComp e.inv (X ≫ (Y ≫ e.hom)) ≪≫
    Bicategory.whiskerLeftIso (P.map e.inv)
      (P.mapComp X (Y ≫ e.hom) ≪≫
        Bicategory.whiskerLeftIso (P.map X)
          (P.mapComp Y e.hom))

/-- First cell in the target-exit block. -/
private def mapConjugationTargetExitFirst
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    P.map e.inv ≫
        (P.map X ≫ ((𝟙 (P.obj a)) ≫
          (P.map Y ≫ P.map e.hom))) ⟶
      P.map e.inv ≫
        (P.map X ≫ (P.map Y ≫ P.map e.hom)) :=
  P.map e.inv ◁ P.map X ◁
    (Bicategory.leftUnitor (P.map Y ≫ P.map e.hom)).hom

/-- Second cell in the target-exit block. -/
private def mapConjugationTargetExitSecond
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    P.map e.inv ≫
        (P.map X ≫ (P.map Y ≫ P.map e.hom)) ⟶
      P.map e.inv ≫ (P.map (X ≫ Y) ≫ P.map e.hom) :=
  P.map e.inv ◁
      (Bicategory.associator (P.map X) (P.map Y)
        (P.map e.hom)).inv ≫
    P.map e.inv ◁ ((P.mapComp X Y).inv ▷ P.map e.hom)

/-- Two-cell projection of the target-exit block. -/
private theorem mapConjugationTargetExit_two
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    mapConjugationTargetExit P e X Y =
      mapConjugationTargetExitFirst P e X Y ≫
        mapConjugationTargetExitSecond P e X Y := by
  rfl

/-- First one-cell source-exit square. -/
private theorem mapConjugationMuIso_core_exit_first
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    (CapTransport.mapConjugationUnitCodomainIso P e X Y).inv ≫
        P.map₂ (mapConjugationSourceExitFirst e X Y) ≫
        (mapConjugationExitSplit1 P e X Y).hom =
      mapConjugationTargetExitFirst P e X Y := by
  simp only [CapTransport.mapConjugationUnitCodomainIso,
    Bicategory.EndConjugation.CapTransport.mapConjugationUnitCodomainIso,
    mapConjugationExitSplit1,
    mapConjugationSourceExitFirst,
    mapConjugationTargetExitFirst,
    Iso.trans_hom, Iso.trans_inv,
    Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_inv,
    Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_left_unitor,
    Category.assoc, Iso.inv_hom_id_assoc]
  bicat_normalize

/-- Literal-endpoint second one-cell source-exit square. -/
private theorem mapConjugationMuIso_core_exit_second_literal
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    (mapConjugationExitSplit1 P e X Y).inv ≫
        P.map₂ (mapConjugationSourceExitSecond e X Y) ≫
        (mapConjugationObjLiteralIso P e (X ≫ Y)).hom =
      mapConjugationTargetExitSecond P e X Y := by
  simp only [mapConjugationExitSplit1,
    mapConjugationSourceExitSecond,
    mapConjugationTargetExitSecond,
    mapConjugationObjLiteralIso_hom,
    Iso.trans_inv, Iso.symm_inv,
    Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_inv,
    Pseudofunctor.map₂_whisker_left,
    Pseudofunctor.map₂_associator_inv,
    Category.assoc, Iso.inv_hom_id_assoc]
  bicat_normalize

/-- Second one-cell source-exit square. -/
private theorem mapConjugationMuIso_core_exit_second
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    (mapConjugationExitSplit1 P e X Y).inv ≫
        P.map₂ (mapConjugationSourceExitSecond e X Y) ≫
        (mapConjugationObjIso P e (X ≫ Y)).hom =
      mapConjugationTargetExitSecond P e X Y := by
  have h := mapConjugationMuIso_core_exit_second_literal P e X Y
  dsimp only [Bicategory.EndConjugation.invConjugationFunctor_obj,
    mappedInverseEquivalence,
    Pseudofunctor.mapEquivalenceViaAdjunction_hom,
    Pseudofunctor.mapEquivalenceViaAdjunction_inv,
    Bicategory.Equivalence.symm_hom,
    Bicategory.Equivalence.symm_inv]
  simpa only [mapConjugationObjIso_hom,
    mapConjugationObjLiteralIso_hom] using h

/-- Structural compatibility after the mapped conjugation unit cell. -/
private theorem mapConjugationMuIso_core_exit
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    (CapTransport.mapConjugationUnitCodomainIso P e X Y).inv ≫
        P.map₂ (CapTransport.mapConjugationSourceExit e X Y) ≫
        (mapConjugationObjIso P e (X ≫ Y)).hom =
      mapConjugationTargetExit P e X Y := by
  rw [mapConjugationSourceExit_map₂_two,
    mapConjugationTargetExit_two]
  let E := mapConjugationExitSplit1 P e X Y
  have h1 := mapConjugationMuIso_core_exit_first P e X Y
  have h2 := mapConjugationMuIso_core_exit_second P e X Y
  calc
    _ = ((CapTransport.mapConjugationUnitCodomainIso P e X Y).inv ≫
          P.map₂ (mapConjugationSourceExitFirst e X Y) ≫ E.hom) ≫
        (E.inv ≫
          P.map₂ (mapConjugationSourceExitSecond e X Y) ≫
          (mapConjugationObjIso P e (X ≫ Y)).hom) := by
      simp only [Category.assoc,
        Iso.hom_inv_id_assoc]
      bicat_normalize
    _ = _ := by
      dsimp only [E]
      rw [h1, h2]
      rfl

/-- Map projection of the three-block source conjugation tensorator. -/
private theorem conjugationMuIso_map₂_three
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    P.map₂ (Bicategory.EndConjugation.conjugationMuIso e X Y).hom =
      P.map₂ (CapTransport.mapConjugationSourceEnter e X Y) ≫
        (P.map₂ (CapTransport.mapConjugationSourceUnit e X Y) ≫
          P.map₂ (CapTransport.mapConjugationSourceExit e X Y)) := by
  let s0 := CapTransport.mapConjugationSourceEnter e X Y
  let s1 := CapTransport.mapConjugationSourceUnit e X Y
  let s2 := CapTransport.mapConjugationSourceExit e X Y
  have h0 := congrArg (fun k => P.map₂ k)
    (conjugationMuIso_hom_three e X Y)
  have h1 := P.toPrelaxFunctor.map₂_comp s1 s2
  have h2 := P.toPrelaxFunctor.map₂_comp s0 (s1 ≫ s2)
  calc
    _ = P.map₂ (s0 ≫ (s1 ≫ s2)) := by
      simpa only [s0, s1, s2,
        Bicategory.EndConjugation.conjugationFunctor_obj] using h0
    _ = P.map₂ s0 ≫ P.map₂ (s1 ≫ s2) := h2
    _ = P.map₂ s0 ≫ (P.map₂ s1 ≫ P.map₂ s2) :=
      congrArg (fun k => P.map₂ s0 ≫ k) h1
    _ = _ := by dsimp only [s0, s1, s2]

/-- Three-block hom projection of the source side of the mapped tensor core. -/
private theorem mapConjugationCoreSource_hom_three
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    (((MonoidalCategory.tensorIso
        (mapConjugationObjIso P e X)
        (mapConjugationObjIso P e Y)).symm ≪≫
      mapConjugationSourceTensorIso P e X Y ≪≫
      mapConjugationObjIso P e (X ≫ Y)).hom) =
      (((mapConjugationObjIso P e X).inv ⊗ₘ
          (mapConjugationObjIso P e Y).inv) ≫
        (P.mapComp
          ((Bicategory.EndConjugation.conjugationFunctor e).obj X)
          ((Bicategory.EndConjugation.conjugationFunctor e).obj Y)).inv ≫
        P.map₂ (CapTransport.mapConjugationSourceEnter e X Y)) ≫
      P.map₂ (CapTransport.mapConjugationSourceUnit e X Y) ≫
      (P.map₂ (CapTransport.mapConjugationSourceExit e X Y) ≫
        (mapConjugationObjIso P e (X ≫ Y)).hom) := by
  simp only [Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.tensorIso_inv,
    mapConjugationSourceTensorIso_hom,
    conjugationMuIso_map₂_three,
    Category.assoc]

/-- Cancellation-normalized mapped conjugation tensor compatibility. -/
private theorem mapConjugationMuIso_core
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    (MonoidalCategory.tensorIso
      (mapConjugationObjIso P e X)
      (mapConjugationObjIso P e Y)).symm ≪≫
      mapConjugationSourceTensorIso P e X Y ≪≫
      mapConjugationObjIso P e (X ≫ Y) =
    mappedConjugationTargetTensorIso P e X Y := by
  apply Iso.ext
  rw [mapConjugationCoreSource_hom_three,
    mappedConjugationTargetTensorIso_hom_three]
  dsimp only [Bicategory.EndConjugation.invConjugationFunctor_obj,
    mappedInverseEquivalence,
    Pseudofunctor.mapEquivalenceViaAdjunction_hom,
    Pseudofunctor.mapEquivalenceViaAdjunction_inv,
    Bicategory.Equivalence.symm_hom,
    Bicategory.Equivalence.symm_inv]
  let d := CapTransport.mapConjugationUnitDomainIso P e X Y
  let c := CapTransport.mapConjugationUnitCodomainIso P e X Y
  let L0 :=
    ((mapConjugationObjIso P e X).inv ⊗ₘ
      (mapConjugationObjIso P e Y).inv) ≫
      (P.mapComp
        ((Bicategory.EndConjugation.conjugationFunctor e).obj X)
        ((Bicategory.EndConjugation.conjugationFunctor e).obj Y)).inv ≫
      P.map₂ (CapTransport.mapConjugationSourceEnter e X Y)
  let L1 := P.map₂ (CapTransport.mapConjugationSourceUnit e X Y)
  let L2 := P.map₂ (CapTransport.mapConjugationSourceExit e X Y) ≫
    (mapConjugationObjIso P e (X ≫ Y)).hom
  have h0 : L0 ≫ d.hom = mapConjugationTargetEnter P e X Y := by
    dsimp only [L0, d]
    simpa only [Category.assoc] using
      mapConjugationMuIso_core_enter P e X Y
  have h1 : d.inv ≫ L1 ≫ c.hom =
      CapTransport.mapConjugationTargetUnit P e X Y := by
    dsimp only [d, c, L1]
    simpa only [Category.assoc] using
      CapTransport.mapConjugationMuIso_core_counit P e X Y
  have h2 : c.inv ≫ L2 = mapConjugationTargetExit P e X Y := by
    dsimp only [c, L2]
    simpa only [Category.assoc] using
      mapConjugationMuIso_core_exit P e X Y
  change L0 ≫ L1 ≫ L2 =
    mapConjugationTargetEnter P e X Y ≫
      CapTransport.mapConjugationTargetUnit P e X Y ≫
      mapConjugationTargetExit P e X Y
  calc
    L0 ≫ L1 ≫ L2 =
        (L0 ≫ d.hom) ≫
          (d.inv ≫ L1 ≫ c.hom) ≫
          (c.inv ≫ L2) := by
      simp only [Category.assoc,
        Iso.hom_inv_id_assoc]
    _ = _ := by
      rw [h0]
      rw [h1, h2]
      rfl

/-- The mapped conjugation object split respects the tensorators. -/
theorem mapConjugationObjIso_tensor
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    mapConjugationSourceTensorIso P e X Y ≪≫
        mapConjugationObjIso P e (X ≫ Y) =
      MonoidalCategory.tensorIso
          (mapConjugationObjIso P e X)
          (mapConjugationObjIso P e Y) ≪≫
        mappedConjugationTargetTensorIso P e X Y := by
  let s := MonoidalCategory.tensorIso
    (mapConjugationObjIso P e X)
    (mapConjugationObjIso P e Y)
  have h := congrArg Iso.hom
    (mapConjugationMuIso_core P e X Y)
  apply Iso.ext
  apply (cancel_epi s.inv).mp
  dsimp only [s] at h ⊢
  simpa only [Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc] using h

/-- Naturality of the mapped conjugation object split. -/
theorem mapConjugationObjIso_naturality
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b)
    {X Y : a ⟶ a} (Γ : X ⟶ Y) :
    P.map₂
        ((Bicategory.EndConjugation.conjugationFunctor e).map Γ) ≫
        (mapConjugationObjIso P e Y).hom =
      (mapConjugationObjIso P e X).hom ≫
        (P.map e.inv ◁ (P.map₂ Γ ▷ P.map e.hom)) := by
  simp only [Bicategory.EndConjugation.conjugationFunctor_map,
    mapConjugationObjIso_hom]
  dsimp only [Bicategory.EndConjugation.conjugationFunctor_obj,
    Bicategory.EndConjugation.invConjugationFunctor_obj,
    Bicategory.postcomp,
    mappedInverseEquivalence,
    Pseudofunctor.mapEquivalenceViaAdjunction_hom,
    Pseudofunctor.mapEquivalenceViaAdjunction_inv,
    Bicategory.Equivalence.symm_hom,
    Bicategory.Equivalence.symm_inv]
  rw [Pseudofunctor.map₂_whisker_left]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  simp only [Pseudofunctor.map₂_whisker_right,
    Bicategory.whiskerLeft_comp,
    Category.assoc]
  rw [Bicategory.whiskerLeft_inv_hom]
  simp only [Category.comp_id]

end CategoryTheory.Bicategory.EndConjugation
