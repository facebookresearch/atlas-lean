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

public import MathlibExt.CategoryTheory.Bicategory.EndConjugation.Word
public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Mate.Squares
public import MathlibExt.CategoryTheory.Bicategory.Adjunction.Equivalence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Mates
import MathlibExt.CategoryTheory.Bicategory.Interchange.Normalized
import MathlibExt.CategoryTheory.Bicategory.Normalize.Using

/-!
# Mixed inverse conjugation and transport of the chosen caps

The mixed tensorator uses the supplied forward and inverse legs and invertible
counit. Transport between two specified equivalences retains those legs, the
original cap equation, and the complete tensor and conjugation-word laws.
The generic implementation is shared by the algebraic strict-target and
identity-end comparison clients.
-/

@[expose] public section

namespace CategoryTheory.Bicategory.EndConjugation.CapTransport

open CategoryTheory Bicategory Pseudofunctor MonoidalCategory
open scoped Bicategory

/-- Tensorator-shaped Iso for a pair `l,r` equipped only with an invertible
counit `r ; l ≅ id`.  This isolates the sole non-structural cell used by
inverse conjugation. -/
def mixedInvConjugationEnterIso
    {B : Type*} [Bicategory B] {a b : B}
    (l : a ⟶ b) (r : b ⟶ a) (X Y : b ⟶ b) :
    (l ≫ (X ≫ r)) ≫ (l ≫ (Y ≫ r)) ≅
      l ≫ (X ≫ ((r ≫ l) ≫ (Y ≫ r))) :=
  Bicategory.associator l (X ≫ r) (l ≫ Y ≫ r) ≪≫
    Bicategory.whiskerLeftIso l
      (Bicategory.associator X r (l ≫ Y ≫ r)) ≪≫
    Bicategory.whiskerLeftIso l
      (Bicategory.whiskerLeftIso X
        (Bicategory.associator r l (Y ≫ r)).symm)

/-- Insert the specified counit between the two inverse-conjugation factors. -/
def mixedInvConjugationCounitIso
    {B : Type*} [Bicategory B] {a b : B}
    (l : a ⟶ b) (r : b ⟶ a) (c : r ≫ l ≅ 𝟙 b)
    (X Y : b ⟶ b) :
    l ≫ (X ≫ ((r ≫ l) ≫ (Y ≫ r))) ≅
      l ≫ (X ≫ ((𝟙 b) ≫ (Y ≫ r))) :=
  Bicategory.whiskerLeftIso l
    (Bicategory.whiskerLeftIso X
      (Bicategory.whiskerRightIso c (Y ≫ r)))

/-- Remove the identity factor and reassociate the inverse-conjugation composite. -/
def mixedInvConjugationExitIso
    {B : Type*} [Bicategory B] {a b : B}
    (l : a ⟶ b) (r : b ⟶ a) (X Y : b ⟶ b) :
    l ≫ (X ≫ ((𝟙 b) ≫ (Y ≫ r))) ≅
      l ≫ ((X ≫ Y) ≫ r) :=
  Bicategory.whiskerLeftIso l
      (Bicategory.whiskerLeftIso X (Bicategory.leftUnitor (Y ≫ r))) ≪≫
    Bicategory.whiskerLeftIso l
      (Bicategory.associator X Y r).symm

/-- The inverse-conjugation tensorator formed using the specified invertible counit. -/
def mixedInvConjugationMuIso
    {B : Type*} [Bicategory B] {a b : B}
    (l : a ⟶ b) (r : b ⟶ a) (c : r ≫ l ≅ 𝟙 b)
    (X Y : b ⟶ b) :
    (l ≫ (X ≫ r)) ≫ (l ≫ (Y ≫ r)) ≅
      l ≫ ((X ≫ Y) ≫ r) :=
  Bicategory.associator l (X ≫ r) (l ≫ Y ≫ r) ≪≫
    Bicategory.whiskerLeftIso l
      (Bicategory.associator X r (l ≫ Y ≫ r)) ≪≫
    Bicategory.whiskerLeftIso l
      (Bicategory.whiskerLeftIso X
        (Bicategory.associator r l (Y ≫ r)).symm) ≪≫
    Bicategory.whiskerLeftIso l
      (Bicategory.whiskerLeftIso X
        (Bicategory.whiskerRightIso c (Y ≫ r))) ≪≫
    Bicategory.whiskerLeftIso l
      (Bicategory.whiskerLeftIso X (Bicategory.leftUnitor (Y ≫ r))) ≪≫
    Bicategory.whiskerLeftIso l
      (Bicategory.associator X Y r).symm

/-- Three-block factorization of the mixed tensorator. -/
theorem mixedInvConjugationMuIso_eq_three
    {B : Type*} [Bicategory B] {a b : B}
    (l : a ⟶ b) (r : b ⟶ a) (c : r ≫ l ≅ 𝟙 b)
    (X Y : b ⟶ b) :
    mixedInvConjugationMuIso l r c X Y =
      mixedInvConjugationEnterIso l r X Y ≪≫
        (mixedInvConjugationCounitIso l r c X Y ≪≫
          mixedInvConjugationExitIso l r X Y) := by
  unfold mixedInvConjugationMuIso
    mixedInvConjugationEnterIso
    mixedInvConjugationCounitIso
    mixedInvConjugationExitIso
  apply Iso.ext
  simp only [Iso.trans_hom, Category.assoc]

/-- The ordinary inverse-conjugation tensorator is the mixed construction
at its specified counit. -/
theorem invConjugationMuIso_eq_mixed
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : b ⟶ b) :
    Bicategory.EndConjugation.conjugationMuIso e.symm X Y =
      mixedInvConjugationMuIso e.hom e.inv e.counit X Y := by
  rfl

/-- The native conjugate Iso transports the original counit. -/
theorem conjugateIso_counit_naturality
    {B : Type*} [Bicategory B] {a b : B}
    {l₁ l₂ : a ⟶ b} {r₁ r₂ : b ⟶ a}
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : l₂ ≅ l₁) :
    let β := Bicategory.conjugateIsoEquiv adj₁ adj₂ α
    (β.hom ▷ l₁) ≫ (r₂ ◁ α.inv) ≫ adj₂.counit =
      adj₁.counit := by
  dsimp only
  let β := Bicategory.conjugateIsoEquiv adj₁ adj₂ α
  let M := Bicategory.leftUnitor l₂ ≪≫
    (α ≪≫ (Bicategory.rightUnitor l₁).symm)
  let N := Bicategory.leftUnitor r₂ ≪≫
    (β.symm ≪≫ (Bicategory.rightUnitor r₁).symm)
  have hmate : Bicategory.mateEquiv adj₁ adj₂ M.hom = N.inv := by
    dsimp only [N]
    simp only [Iso.trans_inv, Iso.symm_inv]
    change _ = ((Bicategory.rightUnitor r₁).hom ≫
      Bicategory.conjugateEquiv adj₁ adj₂ α.hom) ≫
        (Bicategory.leftUnitor r₂).inv
    rw [Bicategory.conjugateEquiv_apply]
    dsimp only [M]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  have hSquare := counitSquare_of_mateEquiv_eq_inv
    adj₁ adj₂ M.hom N hmate
  dsimp only [M, N, β] at hSquare
  simp only [Iso.trans_hom, Iso.symm_hom]
    at hSquare
  bicat_normalize using hSquare

/-- Projection of the corresponding mixed inverse-conjugation block. -/
def invConjugationMuEnter
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : b ⟶ b) :
    (e.hom ≫ (X ≫ e.inv)) ≫ (e.hom ≫ (Y ≫ e.inv)) ⟶
      e.hom ≫ (X ≫ ((e.inv ≫ e.hom) ≫ (Y ≫ e.inv))) := (mixedInvConjugationEnterIso e.hom e.inv X Y).hom

/-- Projection of the corresponding mixed inverse-conjugation block. -/
def invConjugationMuCounit
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : b ⟶ b) :
    e.hom ≫ (X ≫ ((e.inv ≫ e.hom) ≫ (Y ≫ e.inv))) ⟶
      e.hom ≫ (X ≫ ((𝟙 b) ≫ (Y ≫ e.inv))) := (mixedInvConjugationCounitIso e.hom e.inv e.counit X Y).hom

/-- Projection of the corresponding mixed inverse-conjugation block. -/
def invConjugationMuCounitInv
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : b ⟶ b) :
    e.hom ≫ (X ≫ ((𝟙 b) ≫ (Y ≫ e.inv))) ⟶
      e.hom ≫ (X ≫ ((e.inv ≫ e.hom) ≫ (Y ≫ e.inv))) := (mixedInvConjugationCounitIso e.hom e.inv e.counit X Y).inv

/-- Projection of the corresponding mixed inverse-conjugation block. -/
def invConjugationMuExit
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : b ⟶ b) :
    e.hom ≫ (X ≫ ((𝟙 b) ≫ (Y ≫ e.inv))) ⟶
      e.hom ≫ ((X ≫ Y) ≫ e.inv) := (mixedInvConjugationExitIso e.hom e.inv X Y).hom

/-- The complete inverse tensorator is the three supplied mixed blocks. -/
theorem invConjugationMuIso_hom_three
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : b ⟶ b) :
    (Bicategory.EndConjugation.conjugationMuIso e.symm X Y).hom =
      invConjugationMuEnter e X Y ≫
        (invConjugationMuCounit e X Y ≫
          invConjugationMuExit e X Y) := by
  rw [invConjugationMuIso_eq_mixed, mixedInvConjugationMuIso_eq_three]
  rfl

/-- The supplied composite-adjunction counit atom. -/
def transViaAdjunctionCounitFirst
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) :
    (f.inv ≫ e.inv) ≫ (e.hom ≫ f.hom) ⟶ f.inv ≫ f.hom := by
  let τ : f.inv ≫ ((e.inv ≫ e.hom) ≫ f.hom) ⟶
      f.inv ≫ ((𝟙 b) ≫ f.hom) :=
    f.inv ◁ (e.counit.hom ▷ f.hom)
  exact CategoryTheory.bicategoricalComp
    (CategoryTheory.bicategoricalComp (𝟙 _) τ) (𝟙 _)

/-- The supplied composite-adjunction counit atom. -/
def transViaAdjunctionCounitSecond
    {B : Type*} [Bicategory B] {a b c : B}
    (_e : a ≌ b) (f : b ≌ c) :
    f.inv ≫ f.hom ⟶ 𝟙 c :=
  f.counit.hom

/-- Counit projection of the adjunction-preserving composite. -/
theorem transViaAdjunction_counit_hom_expanded
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) :
    (e.transViaAdjunction f).counit.hom =
      𝟙 ((f.inv ≫ e.inv) ≫ e.hom ≫ f.hom) ⊗≫
        f.inv ◁ e.counit.hom ▷ f.hom ⊗≫
        f.counit.hom := by
  rw [Bicategory.Equivalence.transViaAdjunction_counit_hom]
  rfl

/-- The exact composite counit is its two specified atoms. -/
theorem transViaAdjunction_counit_hom_two
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) :
    (e.transViaAdjunction f).counit.hom =
      transViaAdjunctionCounitFirst e f ≫
        transViaAdjunctionCounitSecond e f := by
  rw [transViaAdjunction_counit_hom_expanded]
  dsimp only [transViaAdjunctionCounitFirst,
    transViaAdjunctionCounitSecond]
  bicat_normalize

/-- Forward-orientation projection of the mixed tensorator. -/
def mapConjugationSourceEnter
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    (Bicategory.EndConjugation.conjugationFunctor e).obj X ≫
        (Bicategory.EndConjugation.conjugationFunctor e).obj Y ⟶
      e.inv ≫ (X ≫ ((e.hom ≫ e.inv) ≫ (Y ≫ e.hom))) := invConjugationMuEnter e.symm X Y

/-- Forward-orientation projection of the mixed tensorator. -/
def mapConjugationSourceUnit
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    e.inv ≫ (X ≫ ((e.hom ≫ e.inv) ≫ (Y ≫ e.hom))) ⟶
      e.inv ≫ (X ≫ ((𝟙 a) ≫ (Y ≫ e.hom))) := invConjugationMuCounit e.symm X Y

/-- Forward-orientation projection of the mixed tensorator. -/
def mapConjugationSourceExit
    {B : Type*} [Bicategory B] {a b : B}
    (e : a ≌ b) (X Y : a ⟶ a) :
    e.inv ≫ (X ≫ ((𝟙 a) ≫ (Y ≫ e.hom))) ⟶
      (Bicategory.EndConjugation.conjugationFunctor e).obj (X ≫ Y) := invConjugationMuExit e.symm X Y

/-- Canonical compositor and chosen unit compatibility for conjugation. -/
def mapConjugationTargetUnit
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    P.map e.inv ≫
        (P.map X ≫
          ((P.map e.hom ≫ P.map e.inv) ≫
            (P.map Y ≫ P.map e.hom))) ⟶
      P.map e.inv ≫
        (P.map X ≫
          ((𝟙 (P.obj a)) ≫ (P.map Y ≫ P.map e.hom))) :=
  P.map e.inv ◁ P.map X ◁
    (((P.mapComp e.hom e.inv).inv ≫
      P.map₂ e.unit.inv ≫ (P.mapId a).hom) ▷
        (P.map Y ≫ P.map e.hom))

/-- Canonical compositor and chosen unit compatibility for conjugation. -/
noncomputable def mapConjugationUnitDomainIso
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    P.map
        (e.inv ≫ (X ≫ ((e.hom ≫ e.inv) ≫ (Y ≫ e.hom)))) ≅
      P.map e.inv ≫
        (P.map X ≫
          ((P.map e.hom ≫ P.map e.inv) ≫
            (P.map Y ≫ P.map e.hom))) :=
  by
    let pair :
        P.map (e.hom ≫ e.inv) ≫ P.map (Y ≫ e.hom) ≅
          (P.map e.hom ≫ P.map e.inv) ≫
            (P.map Y ≫ P.map e.hom) :=
      Bicategory.whiskerRightIso
          (P.mapComp e.hom e.inv) (P.map (Y ≫ e.hom)) ≪≫
        Bicategory.whiskerLeftIso
          (P.map e.hom ≫ P.map e.inv) (P.mapComp Y e.hom)
    exact P.mapComp e.inv
        (X ≫ ((e.hom ≫ e.inv) ≫ (Y ≫ e.hom))) ≪≫
      Bicategory.whiskerLeftIso (P.map e.inv)
        (P.mapComp X ((e.hom ≫ e.inv) ≫ (Y ≫ e.hom)) ≪≫
          Bicategory.whiskerLeftIso (P.map X)
            (P.mapComp (e.hom ≫ e.inv) (Y ≫ e.hom) ≪≫ pair))

/-- Canonical compositor and chosen unit compatibility for conjugation. -/
noncomputable def mapConjugationUnitCodomainIso
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    P.map (e.inv ≫ (X ≫ ((𝟙 a) ≫ (Y ≫ e.hom)))) ≅
      P.map e.inv ≫
        (P.map X ≫
          ((𝟙 (P.obj a)) ≫ (P.map Y ≫ P.map e.hom))) :=
  by
    let pair :
        P.map (𝟙 a) ≫ P.map (Y ≫ e.hom) ≅
          (𝟙 (P.obj a)) ≫ (P.map Y ≫ P.map e.hom) :=
      Bicategory.whiskerRightIso
          (P.mapId a) (P.map (Y ≫ e.hom)) ≪≫
        Bicategory.whiskerLeftIso
          (𝟙 (P.obj a)) (P.mapComp Y e.hom)
    exact P.mapComp e.inv (X ≫ ((𝟙 a) ≫ (Y ≫ e.hom))) ≪≫
      Bicategory.whiskerLeftIso (P.map e.inv)
        (P.mapComp X ((𝟙 a) ≫ (Y ≫ e.hom)) ≪≫
          Bicategory.whiskerLeftIso (P.map X)
            (P.mapComp (𝟙 a) (Y ≫ e.hom) ≪≫ pair))

/-- Canonical compositor and chosen unit compatibility for conjugation. -/
theorem mapConjugationMuIso_core_counit_inner
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (_X Y : a ⟶ a) :
    let R := Y ≫ e.hom
    let cA := P.mapComp e.hom e.inv
    let cR := P.mapComp Y e.hom
    let tInv :
        (P.map e.hom ≫ P.map e.inv) ≫
            (P.map Y ≫ P.map e.hom) ⟶
          P.map (e.hom ≫ e.inv) ≫ P.map R :=
      (cA.inv ▷ (P.map Y ≫ P.map e.hom)) ≫
        (P.map (e.hom ≫ e.inv) ◁ cR.inv)
    let tHom :
        P.map (𝟙 a) ≫ P.map R ⟶
          (𝟙 (P.obj a)) ≫ (P.map Y ≫ P.map e.hom) :=
      ((P.mapId a).hom ▷ P.map R) ≫
        ((𝟙 (P.obj a)) ◁ cR.hom)
    tInv ≫
        ((P.mapComp (e.hom ≫ e.inv) R).inv ≫
          P.map₂ (e.unit.inv ▷ R) ≫
          (P.mapComp (𝟙 a) R).hom) ≫
        tHom =
      (cA.inv ≫ P.map₂ e.unit.inv ≫ (P.mapId a).hom) ▷
        (P.map Y ≫ P.map e.hom) := by
  dsimp only
  have h1 :
      (P.mapComp (e.hom ≫ e.inv) (Y ≫ e.hom)).inv ≫
          P.map₂ (e.unit.inv ▷ (Y ≫ e.hom)) ≫
          (P.mapComp (𝟙 a) (Y ≫ e.hom)).hom =
        P.map₂ e.unit.inv ▷ P.map (Y ≫ e.hom) := by
    rw [Pseudofunctor.map₂_whisker_right]
    simp only [Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [h1]
  bicat_normalize

/-- Canonical compositor and chosen unit compatibility for conjugation. -/
theorem mapConjugationMuIso_core_counit
    {B C : Type*} [Bicategory B] [Bicategory C]
    (P : B ⥤ᵖ C) {a b : B} (e : a ≌ b) (X Y : a ⟶ a) :
    (mapConjugationUnitDomainIso P e X Y).inv ≫
        P.map₂ (mapConjugationSourceUnit e X Y) ≫
        (mapConjugationUnitCodomainIso P e X Y).hom =
      mapConjugationTargetUnit P e X Y := by
  have h := mapConjugationMuIso_core_counit_inner P e X Y
  have hLift := congrArg
    (fun k => Bicategory.whiskerLeft (P.map e.inv)
      (Bicategory.whiskerLeft (P.map X) k)) h
  dsimp only [mapConjugationUnitDomainIso,
    mapConjugationUnitCodomainIso,
    mapConjugationSourceUnit, invConjugationMuCounit,
    mixedInvConjugationCounitIso, mapConjugationTargetUnit,
    Bicategory.Equivalence.symm] at hLift ⊢
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerRightIso_inv,
    Pseudofunctor.map₂_whisker_left,
    Bicategory.whiskerLeft_comp,
    Category.assoc,
    Iso.inv_hom_id_assoc]
  bicat_normalize using hLift

universe u v w

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- Change the forward leg of inverse conjugation using the specified hom isomorphism. -/
noncomputable def capTransportLeftIsoAt
    (d s : a ≌ b) (α : d.hom ≅ s.hom) (W : b ⟶ b) :
    d.hom ≫ (W ≫ d.inv) ≅ s.hom ≫ (W ≫ d.inv) :=
  Bicategory.whiskerRightIso α (W ≫ d.inv)

/-- Change the inverse leg of inverse conjugation using the inverse of the specified isomorphism. -/
noncomputable def capTransportRightIsoAt
    (d s : a ≌ b) (β : s.inv ≅ d.inv) (W : b ⟶ b) :
    s.hom ≫ (W ≫ d.inv) ≅ s.hom ≫ (W ≫ s.inv) :=
  Bicategory.whiskerLeftIso s.hom
    (Bicategory.whiskerLeftIso W β.symm)

/-- Compare inverse conjugation by two equivalences using the specified forward and inverse legs. -/
noncomputable def capTransportIsoAt
    (d s : a ≌ b) (α : d.hom ≅ s.hom) (β : s.inv ≅ d.inv)
    (W : b ⟶ b) :
    (conjugationFunctor d.symm).obj W ≅ (conjugationFunctor s.symm).obj W :=
  capTransportLeftIsoAt d s α W ≪≫ capTransportRightIsoAt d s β W

theorem capTransportIsoAt_factor
    (d s : a ≌ b) (α : d.hom ≅ s.hom) (β : s.inv ≅ d.inv)
    (W : b ⟶ b) :
    capTransportIsoAt d s α β W =
      capTransportLeftIsoAt d s α W ≪≫ capTransportRightIsoAt d s β W := rfl

/-- Transport the original counit across the specified change of forward leg. -/
noncomputable def capTransportMiddleCounitIso
    (d s : a ≌ b) (α : d.hom ≅ s.hom) :
    d.inv ≫ s.hom ≅ 𝟙 b :=
  Bicategory.whiskerLeftIso d.inv α.symm ≪≫ d.counit

theorem capTransportMiddleCounitIso_hom
    (d s : a ≌ b) (α : d.hom ≅ s.hom) :
    (capTransportMiddleCounitIso d s α).hom =
      (d.inv ◁ α.inv) ≫ d.counit.hom := rfl

/-- Transport the original counit across the specified changes of both adjunction legs. -/
noncomputable def capTransportCounitIso
    (d s : a ≌ b) (α : d.hom ≅ s.hom) (β : s.inv ≅ d.inv) :
    s.inv ≫ s.hom ≅ 𝟙 b :=
  Bicategory.whiskerRightIso β s.hom ≪≫ capTransportMiddleCounitIso d s α

theorem capTransportCounitIso_hom
    (d s : a ≌ b) (α : d.hom ≅ s.hom) (β : s.inv ≅ d.inv) :
    (capTransportCounitIso d s α β).hom =
      (β.hom ▷ s.hom) ≫ (capTransportMiddleCounitIso d s α).hom := rfl

theorem capTransportCounitIso_eq
    (d s : a ≌ b) (α : d.hom ≅ s.hom) (β : s.inv ≅ d.inv)
    (hcap : (β.hom ▷ s.hom) ≫ (d.inv ◁ α.inv) ≫ d.counit.hom =
      s.counit.hom) :
    capTransportCounitIso d s α β = s.counit := by
  apply Iso.ext
  simpa only [capTransportCounitIso, capTransportMiddleCounitIso,
    Iso.trans_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_hom, Iso.symm_hom, Category.assoc] using hcap

/-- Change both forward-leg occurrences in the middle word of the inverse-conjugation tensorator. -/
noncomputable def capTransportLeftMiddleIso
    (d s : a ≌ b) (α : d.hom ≅ s.hom) (U V : b ⟶ b) :
    s.hom ≫ (U ≫ ((d.inv ≫ s.hom) ≫ (V ≫ d.inv))) ≅
      d.hom ≫ (U ≫ ((d.inv ≫ d.hom) ≫ (V ≫ d.inv))) :=
  let tailS := U ≫ ((d.inv ≫ s.hom) ≫ (V ≫ d.inv))
  let inner := Bicategory.whiskerLeftIso d.inv α.symm
  Bicategory.whiskerRightIso α.symm tailS ≪≫
    Bicategory.whiskerLeftIso d.hom
      (Bicategory.whiskerLeftIso U
        (Bicategory.whiskerRightIso inner (V ≫ d.inv)))

theorem
    capTransportLeft_enter
    (d s : a ≌ b)
    (α : d.hom ≅ s.hom)
    (U V : b ⟶ b) :
    let aU := capTransportLeftIsoAt d s α U
    let aV := capTransportLeftIsoAt d s α V
    let middle :=
      capTransportLeftMiddleIso d s α U V
    (MonoidalCategory.tensorIso aU aV).symm ≪≫
        mixedInvConjugationEnterIso d.hom d.inv U V =
      mixedInvConjugationEnterIso s.hom d.inv U V ≪≫ middle := by
  dsimp only
  let aU := capTransportLeftIsoAt d s α U
  let aV := capTransportLeftIsoAt d s α V
  let middle :=
    capTransportLeftMiddleIso d s α U V
  rw [Bicategory.tensorIso_eq_twoFactorComparisonIso aU aV]
  apply Iso.ext
  change (Bicategory.twoFactorComparisonIso aU aV).inv ≫
      (mixedInvConjugationEnterIso d.hom d.inv U V).hom =
    (mixedInvConjugationEnterIso s.hom d.inv U V).hom ≫ middle.hom
  unfold aU aV middle
  unfold capTransportLeftIsoAt
    capTransportLeftMiddleIso
    mixedInvConjugationEnterIso Bicategory.twoFactorComparisonIso
  dsimp only
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_inv,
    Category.assoc]
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
    interchange_normalized

theorem
    capTransportLeft_exit
    (d s : a ≌ b)
    (α : d.hom ≅ s.hom)
    (U V : b ⟶ b) :
    let middle :=
      capTransportLeftMiddleIso d s α U V
    let cA := capTransportMiddleCounitIso d s α
    let aUV := capTransportLeftIsoAt d s α (U ≫ V)
    middle ≪≫
        (mixedInvConjugationCounitIso d.hom d.inv d.counit U V ≪≫
          mixedInvConjugationExitIso d.hom d.inv U V) =
      mixedInvConjugationCounitIso s.hom d.inv cA U V ≪≫
        (mixedInvConjugationExitIso s.hom d.inv U V ≪≫
          aUV.symm) := by
  dsimp only
  let cA := capTransportMiddleCounitIso d s α
  let tail :=
    Bicategory.whiskerLeftIso U
        (Bicategory.whiskerRightIso cA (V ≫ d.inv)) ≪≫
      (Bicategory.whiskerLeftIso U
          (Bicategory.leftUnitor (V ≫ d.inv)) ≪≫
        (Bicategory.associator U V d.inv).symm)
  apply Iso.ext
  have h := Bicategory.whisker_exchange α.inv tail.hom
  simpa only [tail, cA,
    capTransportMiddleCounitIso,
    capTransportLeftMiddleIso,
    capTransportLeftIsoAt,
    mixedInvConjugationCounitIso, mixedInvConjugationExitIso,
    Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerRightIso_inv, Bicategory.whiskerLeft_comp,
    Bicategory.comp_whiskerRight, Category.assoc] using h.symm

theorem
    capTransportLeftIsoAt_tensor_pre
    (d s : a ≌ b)
    (α : d.hom ≅ s.hom)
    (U V : b ⟶ b) :
    let aU := capTransportLeftIsoAt d s α U
    let aV := capTransportLeftIsoAt d s α V
    let aUV := capTransportLeftIsoAt d s α (U ≫ V)
    let cA := capTransportMiddleCounitIso d s α
    (MonoidalCategory.tensorIso aU aV).symm ≪≫
        Bicategory.EndConjugation.conjugationMuIso d.symm U V =
      mixedInvConjugationMuIso s.hom d.inv cA U V ≪≫ aUV.symm := by
  dsimp only
  let aU := capTransportLeftIsoAt d s α U
  let aV := capTransportLeftIsoAt d s α V
  let aUV := capTransportLeftIsoAt d s α (U ≫ V)
  let middle :=
    capTransportLeftMiddleIso d s α U V
  let cA := capTransportMiddleCounitIso d s α
  let tensor := MonoidalCategory.tensorIso aU aV
  let enterD := mixedInvConjugationEnterIso d.hom d.inv U V
  let counitD := mixedInvConjugationCounitIso
    d.hom d.inv d.counit U V
  let exitD := mixedInvConjugationExitIso d.hom d.inv U V
  let enterA := mixedInvConjugationEnterIso s.hom d.inv U V
  let counitA := mixedInvConjugationCounitIso
    s.hom d.inv cA U V
  let exitA := mixedInvConjugationExitIso s.hom d.inv U V
  let muD := Bicategory.EndConjugation.conjugationMuIso d.symm U V
  let muA := mixedInvConjugationMuIso s.hom d.inv cA U V
  have hD : muD = enterD ≪≫ (counitD ≪≫ exitD) :=
    (invConjugationMuIso_eq_mixed d U V).trans
      (mixedInvConjugationMuIso_eq_three d.hom d.inv d.counit U V)
  have hA : muA = enterA ≪≫ (counitA ≪≫ exitA) :=
    mixedInvConjugationMuIso_eq_three s.hom d.inv cA U V
  have hEnter :=
    capTransportLeft_enter d s α U V
  have hExit :=
    capTransportLeft_exit d s α U V
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
    change tensor.symm ≪≫ muD = muA ≪≫ aUV.symm
    rw [hD, hA]
    calc
      tensor.symm ≪≫ (enterD ≪≫ (counitD ≪≫ exitD)) =
          (tensor.symm ≪≫ enterD) ≪≫
            (counitD ≪≫ exitD) :=
        (Iso.trans_assoc tensor.symm enterD (counitD ≪≫ exitD)).symm
      _ = (enterA ≪≫ middle) ≪≫
            (counitD ≪≫ exitD) := by rw [hEnter]
      _ = enterA ≪≫
            (middle ≪≫ (counitD ≪≫ exitD)) :=
        Iso.trans_assoc enterA middle (counitD ≪≫ exitD)
      _ = enterA ≪≫
            (counitA ≪≫ (exitA ≪≫ aUV.symm)) := by rw [hExit]
      _ = (enterA ≪≫ (counitA ≪≫ exitA)) ≪≫
            aUV.symm := by simp only [Iso.trans_assoc]

theorem
    capTransportLeftIsoAt_tensor
    (d s : a ≌ b)
    (α : d.hom ≅ s.hom)
    (U V : b ⟶ b) :
    let aU := capTransportLeftIsoAt d s α U
    let aV := capTransportLeftIsoAt d s α V
    let aUV := capTransportLeftIsoAt d s α (U ≫ V)
    let cA := capTransportMiddleCounitIso d s α
    Bicategory.EndConjugation.conjugationMuIso d.symm U V ≪≫ aUV =
      MonoidalCategory.tensorIso aU aV ≪≫
        mixedInvConjugationMuIso s.hom d.inv cA U V := by
  dsimp only
  let aU := capTransportLeftIsoAt d s α U
  let aV := capTransportLeftIsoAt d s α V
  let tensor := MonoidalCategory.tensorIso aU aV
  let aUV := capTransportLeftIsoAt d s α (U ≫ V)
  let cA := capTransportMiddleCounitIso d s α
  let muD := Bicategory.EndConjugation.conjugationMuIso d.symm U V
  let muA := mixedInvConjugationMuIso s.hom d.inv cA U V
  have hPre :=
    capTransportLeftIsoAt_tensor_pre d s α U V
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
    change muD ≪≫ aUV = tensor ≪≫ muA
    calc
      muD ≪≫ aUV =
          (tensor ≪≫ tensor.symm) ≪≫ (muD ≪≫ aUV) := by
        simp only [Iso.self_symm_id, Iso.refl_trans]
      _ = tensor ≪≫ ((tensor.symm ≪≫ muD) ≪≫ aUV) := by
        simp only [Iso.trans_assoc]
      _ = tensor ≪≫ ((muA ≪≫ aUV.symm) ≪≫ aUV) := by
        rw [hPre]
      _ = tensor ≪≫ muA := by
        simp only [Iso.trans_assoc, Iso.symm_self_id,
          Iso.trans_refl]

/-- Transport both inverse-equivalence factors in the middle of the complete right cap word. -/
noncomputable def
    capTransportRightMiddleIso
    (d s : a ≌ b)
    (β : s.inv ≅ d.inv)
    (U V : b ⟶ b) :
    s.hom ≫ (U ≫ ((s.inv ≫ s.hom) ≫ (V ≫ s.inv))) ≅
      s.hom ≫ (U ≫ ((d.inv ≫ s.hom) ≫ (V ≫ d.inv))) := by
  let inner := Bicategory.whiskerRightIso β s.hom
  let stepInner := Bicategory.whiskerLeftIso s.hom
    (Bicategory.whiskerLeftIso U
      (Bicategory.whiskerRightIso inner (V ≫ s.inv)))
  let stepOuter := Bicategory.whiskerLeftIso s.hom
    (Bicategory.whiskerLeftIso U
      (Bicategory.whiskerLeftIso (d.inv ≫ s.hom)
        (Bicategory.whiskerLeftIso V β)))
  exact stepInner ≪≫ stepOuter

theorem
    capTransportRight_enter
    (d s : a ≌ b)
    (β : s.inv ≅ d.inv)
    (U V : b ⟶ b) :
    let bU := capTransportRightIsoAt d s β U
    let bV := capTransportRightIsoAt d s β V
    let middle :=
      capTransportRightMiddleIso d s β U V
    (MonoidalCategory.tensorIso bU bV).symm ≪≫
        mixedInvConjugationEnterIso s.hom d.inv U V =
      mixedInvConjugationEnterIso s.hom s.inv U V ≪≫ middle := by
  dsimp only
  let bU := capTransportRightIsoAt d s β U
  let bV := capTransportRightIsoAt d s β V
  let middle :=
    capTransportRightMiddleIso d s β U V
  rw [Bicategory.tensorIso_eq_twoFactorComparisonIso bU bV]
  apply Iso.ext
  change (Bicategory.twoFactorComparisonIso bU bV).inv ≫
      (mixedInvConjugationEnterIso s.hom d.inv U V).hom =
    (mixedInvConjugationEnterIso s.hom s.inv U V).hom ≫ middle.hom
  unfold bU bV middle
  unfold capTransportRightIsoAt
    capTransportRightMiddleIso
    mixedInvConjugationEnterIso Bicategory.twoFactorComparisonIso
  dsimp only
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_inv,
    Bicategory.whiskerRightIso_inv,
    Category.assoc]
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
    interchange_normalized

theorem
    capTransportRight_exit
    (d s : a ≌ b)
    (α : d.hom ≅ s.hom)
    (β : s.inv ≅ d.inv)
    (U V : b ⟶ b) :
    let middle :=
      capTransportRightMiddleIso d s β U V
    let cA := capTransportMiddleCounitIso d s α
    let cB := capTransportCounitIso d s α β
    let bUV := capTransportRightIsoAt d s β (U ≫ V)
    middle ≪≫
        (mixedInvConjugationCounitIso s.hom d.inv cA U V ≪≫
          mixedInvConjugationExitIso s.hom d.inv U V) =
      mixedInvConjugationCounitIso
          s.hom s.inv cB U V ≪≫
        (mixedInvConjugationExitIso s.hom s.inv U V ≪≫
          bUV.symm) := by
  dsimp only
  let middle :=
    capTransportRightMiddleIso d s β U V
  let cA := capTransportMiddleCounitIso d s α
  let cB := capTransportCounitIso d s α β
  let bUV := capTransportRightIsoAt d s β (U ≫ V)
  apply Iso.ext
  unfold capTransportRightMiddleIso
    capTransportRightIsoAt
    capTransportMiddleCounitIso
    mixedInvConjugationCounitIso
    mixedInvConjugationExitIso
  dsimp only
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_inv,
    Category.assoc]
  rw [capTransportCounitIso_hom d s α β]
  rw [capTransportMiddleCounitIso_hom d s α]
  simp only [Bicategory.whiskerLeft_comp,
    Bicategory.comp_whiskerRight, Category.assoc]
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
    interchange_normalized

theorem
    capTransportRightIsoAt_tensor_pre
    (d s : a ≌ b)
    (α : d.hom ≅ s.hom)
    (β : s.inv ≅ d.inv)
    (U V : b ⟶ b) :
    let bU := capTransportRightIsoAt d s β U
    let bV := capTransportRightIsoAt d s β V
    let bUV := capTransportRightIsoAt d s β (U ≫ V)
    let cA := capTransportMiddleCounitIso d s α
    let cB := capTransportCounitIso d s α β
    (MonoidalCategory.tensorIso bU bV).symm ≪≫
        mixedInvConjugationMuIso s.hom d.inv cA U V =
      mixedInvConjugationMuIso s.hom s.inv cB U V ≪≫
        bUV.symm := by
  dsimp only
  let bU := capTransportRightIsoAt d s β U
  let bV := capTransportRightIsoAt d s β V
  let bUV := capTransportRightIsoAt d s β (U ≫ V)
  let middle :=
    capTransportRightMiddleIso d s β U V
  let cA := capTransportMiddleCounitIso d s α
  let cB := capTransportCounitIso d s α β
  let tensor := MonoidalCategory.tensorIso bU bV
  let enterA := mixedInvConjugationEnterIso s.hom d.inv U V
  let counitA := mixedInvConjugationCounitIso
    s.hom d.inv cA U V
  let exitA := mixedInvConjugationExitIso s.hom d.inv U V
  let enterB := mixedInvConjugationEnterIso s.hom s.inv U V
  let counitB := mixedInvConjugationCounitIso
    s.hom s.inv cB U V
  let exitB := mixedInvConjugationExitIso s.hom s.inv U V
  let muA := mixedInvConjugationMuIso s.hom d.inv cA U V
  let muB := mixedInvConjugationMuIso s.hom s.inv cB U V
  have hA : muA = enterA ≪≫ (counitA ≪≫ exitA) :=
    mixedInvConjugationMuIso_eq_three s.hom d.inv cA U V
  have hB : muB = enterB ≪≫ (counitB ≪≫ exitB) :=
    mixedInvConjugationMuIso_eq_three s.hom s.inv cB U V
  have hEnter :=
    capTransportRight_enter d s β U V
  have hExit :=
    capTransportRight_exit d s α β U V
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
    change tensor.symm ≪≫ muA = muB ≪≫ bUV.symm
    rw [hA, hB]
    calc
      tensor.symm ≪≫ (enterA ≪≫ (counitA ≪≫ exitA)) =
          (tensor.symm ≪≫ enterA) ≪≫
            (counitA ≪≫ exitA) :=
        (Iso.trans_assoc tensor.symm enterA (counitA ≪≫ exitA)).symm
      _ = (enterB ≪≫ middle) ≪≫
            (counitA ≪≫ exitA) := by rw [hEnter]
      _ = enterB ≪≫
            (middle ≪≫ (counitA ≪≫ exitA)) :=
        Iso.trans_assoc enterB middle (counitA ≪≫ exitA)
      _ = enterB ≪≫
            (counitB ≪≫ (exitB ≪≫ bUV.symm)) := by rw [hExit]
      _ = (enterB ≪≫ (counitB ≪≫ exitB)) ≪≫
            bUV.symm := by simp only [Iso.trans_assoc]

theorem
    capTransportRightIsoAt_tensor
    (d s : a ≌ b)
    (α : d.hom ≅ s.hom)
    (β : s.inv ≅ d.inv)
    (hcap : (β.hom ▷ s.hom) ≫ (d.inv ◁ α.inv) ≫ d.counit.hom =
      s.counit.hom)
    (U V : b ⟶ b) :
    let bU := capTransportRightIsoAt d s β U
    let bV := capTransportRightIsoAt d s β V
    let bUV := capTransportRightIsoAt d s β (U ≫ V)
    let cA := capTransportMiddleCounitIso d s α
    mixedInvConjugationMuIso s.hom d.inv cA U V ≪≫ bUV =
      MonoidalCategory.tensorIso bU bV ≪≫
        Bicategory.EndConjugation.conjugationMuIso s.symm U V := by
  dsimp only
  let bU := capTransportRightIsoAt d s β U
  let bV := capTransportRightIsoAt d s β V
  let bUV := capTransportRightIsoAt d s β (U ≫ V)
  let cA := capTransportMiddleCounitIso d s α
  let cB := capTransportCounitIso d s α β
  let tensor := MonoidalCategory.tensorIso bU bV
  let muA := mixedInvConjugationMuIso s.hom d.inv cA U V
  let muB := mixedInvConjugationMuIso s.hom s.inv cB U V
  let muS := Bicategory.EndConjugation.conjugationMuIso s.symm U V
  have hPre :=
    capTransportRightIsoAt_tensor_pre d s α β U V
  have hCounit := capTransportCounitIso_eq d s α β hcap
  have hMixed0 := congrArg
    (fun c => mixedInvConjugationMuIso
      s.hom s.inv c U V) hCounit
  have hMixed : muB = muS := by
    set_option backward.isDefEq.respectTransparency false in
    set_option backward.isDefEq.respectTransparency.types false in
      exact hMixed0.trans (invConjugationMuIso_eq_mixed s U V).symm
  have hTransport : tensor.symm ≪≫ (muA ≪≫ bUV) = muS := by
    set_option backward.isDefEq.respectTransparency false in
    set_option backward.isDefEq.respectTransparency.types false in
      calc
        tensor.symm ≪≫ (muA ≪≫ bUV) =
            (tensor.symm ≪≫ muA) ≪≫ bUV :=
          (Iso.trans_assoc tensor.symm muA bUV).symm
        _ = (muB ≪≫ bUV.symm) ≪≫ bUV := by rw [hPre]
        _ = muB := by simp only [Iso.trans_assoc,
          Iso.symm_self_id, Iso.trans_refl]
        _ = muS := hMixed
  have hLift := congrArg (fun z => tensor ≪≫ z) hTransport
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
    simpa only [Iso.trans_assoc, Iso.self_symm_id_assoc] using hLift

theorem
    capTransportIsoAt_tensor
    (d s : a ≌ b)
    (α : d.hom ≅ s.hom)
    (β : s.inv ≅ d.inv)
    (hcap : (β.hom ▷ s.hom) ≫ (d.inv ◁ α.inv) ≫ d.counit.hom =
      s.counit.hom)
    (U V : b ⟶ b) :
    let tU := capTransportIsoAt d s α β U
    let tV := capTransportIsoAt d s α β V
    let tUV := capTransportIsoAt d s α β (U ≫ V)
    Bicategory.EndConjugation.conjugationMuIso d.symm U V ≪≫ tUV =
      MonoidalCategory.tensorIso tU tV ≪≫
        Bicategory.EndConjugation.conjugationMuIso s.symm U V := by
  dsimp only
  let aU := capTransportLeftIsoAt d s α U
  let aV := capTransportLeftIsoAt d s α V
  let aUV := capTransportLeftIsoAt d s α (U ≫ V)
  let bU := capTransportRightIsoAt d s β U
  let bV := capTransportRightIsoAt d s β V
  let bUV := capTransportRightIsoAt d s β (U ≫ V)
  let tU := capTransportIsoAt d s α β U
  let tV := capTransportIsoAt d s α β V
  let tUV := capTransportIsoAt d s α β (U ≫ V)
  let tensorA := MonoidalCategory.tensorIso aU aV
  let tensorB := MonoidalCategory.tensorIso bU bV
  let tensorT := MonoidalCategory.tensorIso tU tV
  let cA := capTransportMiddleCounitIso d s α
  let muD := Bicategory.EndConjugation.conjugationMuIso d.symm U V
  let muA := mixedInvConjugationMuIso s.hom d.inv cA U V
  let muS := Bicategory.EndConjugation.conjugationMuIso s.symm U V
  have hLeft :=
    capTransportLeftIsoAt_tensor d s α U V
  have hRight :=
    capTransportRightIsoAt_tensor d s α β hcap U V
  have htU := capTransportIsoAt_factor d s α β U
  have htV := capTransportIsoAt_factor d s α β V
  have htUV := capTransportIsoAt_factor d s α β (U ≫ V)
  have hTensor : tensorA ≪≫ tensorB = tensorT := by
    dsimp only [tensorA, tensorB, tensorT, tU, tV]
    rw [htU, htV]
    apply Iso.ext
    change (aU.hom ⊗ₘ aV.hom) ≫ (bU.hom ⊗ₘ bV.hom) =
      (aU.hom ≫ bU.hom) ⊗ₘ (aV.hom ≫ bV.hom)
    exact MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
    change muD ≪≫ tUV = tensorT ≪≫ muS
    dsimp only [tUV]
    rw [htUV]
    calc
      muD ≪≫ (aUV ≪≫ bUV) =
          (muD ≪≫ aUV) ≪≫ bUV :=
        (Iso.trans_assoc muD aUV bUV).symm
      _ = (tensorA ≪≫ muA) ≪≫ bUV := by rw [hLeft]
      _ = tensorA ≪≫ (muA ≪≫ bUV) :=
        Iso.trans_assoc tensorA muA bUV
      _ = tensorA ≪≫ (tensorB ≪≫ muS) := by rw [hRight]
      _ = (tensorA ≪≫ tensorB) ≪≫ muS :=
        (Iso.trans_assoc tensorA tensorB muS).symm
      _ = tensorT ≪≫ muS := by rw [hTensor]

theorem capTransportIsoAt_tensor_of_mate
    (d s : a ≌ b) (α : d.hom ≅ s.hom) (U V : b ⟶ b) :
    let β := Bicategory.conjugateIsoEquiv s.adj d.adj α
    conjugationMuIso d.symm U V ≪≫ capTransportIsoAt d s α β (U ≫ V) =
      MonoidalCategory.tensorIso
          (capTransportIsoAt d s α β U) (capTransportIsoAt d s α β V) ≪≫
        conjugationMuIso s.symm U V := by
  dsimp only
  exact capTransportIsoAt_tensor d s α
    (Bicategory.conjugateIsoEquiv s.adj d.adj α)
    (conjugateIso_counit_naturality s.adj d.adj α) U V

theorem capTransportIsoAt_hom
    (d s : a ≌ b) (α : d.hom ≅ s.hom) (β : s.inv ≅ d.inv)
    (W : b ⟶ b) :
    (capTransportIsoAt d s α β W).hom =
      (α.hom ▷ (W ≫ d.inv)) ≫ (s.hom ◁ (W ◁ β.inv)) := rfl

theorem capTransportIsoAt_naturality
    (d s : a ≌ b) (α : d.hom ≅ s.hom) (β : s.inv ≅ d.inv)
    {W Z : b ⟶ b} (Γ : W ⟶ Z) :
    (conjugationFunctor d.symm).map Γ ≫ (capTransportIsoAt d s α β Z).hom =
      (capTransportIsoAt d s α β W).hom ≫ (conjugationFunctor s.symm).map Γ := by
  change (d.hom ◁ (Γ ▷ d.inv)) ≫
      ((α.hom ▷ (Z ≫ d.inv)) ≫ (s.hom ◁ (Z ◁ β.inv))) =
    ((α.hom ▷ (W ≫ d.inv)) ≫ (s.hom ◁ (W ◁ β.inv))) ≫
      (s.hom ◁ (Γ ▷ s.inv))
  interchange_normalized

theorem capTransportIsoAt_naturality_iso
    (d s : a ≌ b) (α : d.hom ≅ s.hom) (β : s.inv ≅ d.inv)
    {W Z : b ⟶ b} (φ : W ≅ Z) :
    (conjugationFunctor d.symm).mapIso φ ≪≫ capTransportIsoAt d s α β Z =
      capTransportIsoAt d s α β W ≪≫ (conjugationFunctor s.symm).mapIso φ := by
  apply Iso.ext
  exact capTransportIsoAt_naturality d s α β φ.hom

/-- Whole-word transport; the hypothesis concerns only the chosen caps. -/
theorem capTransportConjugationWordIso
    (d s : a ≌ b) (α : d.hom ≅ s.hom) (β : s.inv ≅ d.inv)
    (hcap : (β.hom ▷ s.hom) ≫ (d.inv ◁ α.inv) ≫ d.counit.hom =
      s.counit.hom)
    {U V U' V' : b ⟶ b} (φ : U ≫ V ≅ U' ≫ V') :
    conjugationWordIso d U V U' V' φ =
      MonoidalCategory.tensorIso
          (capTransportIsoAt d s α β U) (capTransportIsoAt d s α β V) ≪≫
        (conjugationWordIso s U V U' V' φ ≪≫
          (MonoidalCategory.tensorIso
            (capTransportIsoAt d s α β U')
            (capTransportIsoAt d s α β V')).symm) := by
  let muDS := conjugationMuIso d.symm U V
  let muDT := conjugationMuIso d.symm U' V'
  let muSS := conjugationMuIso s.symm U V
  let muST := conjugationMuIso s.symm U' V'
  let tensorS := MonoidalCategory.tensorIso
    (capTransportIsoAt d s α β U) (capTransportIsoAt d s α β V)
  let tensorT := MonoidalCategory.tensorIso
    (capTransportIsoAt d s α β U') (capTransportIsoAt d s α β V')
  let tSource := capTransportIsoAt d s α β (U ≫ V)
  let tTarget := capTransportIsoAt d s α β (U' ≫ V')
  let mappedD := (conjugationFunctor d.symm).mapIso φ
  let mappedS := (conjugationFunctor s.symm).mapIso φ
  have hMuS : muDS ≪≫ tSource = tensorS ≪≫ muSS :=
    capTransportIsoAt_tensor d s α β hcap U V
  have hMuT : muDT ≪≫ tTarget = tensorT ≪≫ muST :=
    capTransportIsoAt_tensor d s α β hcap U' V'
  have hNat : mappedD ≪≫ tTarget = tSource ≪≫ mappedS :=
    capTransportIsoAt_naturality_iso d s α β φ
  have hTarget : tTarget ≪≫ (muST.symm ≪≫ tensorT.symm) = muDT.symm := by
    apply Iso.ext
    have hInv := congrArg Iso.inv hMuT
    change tTarget.inv ≫ muDT.inv = muST.inv ≫ tensorT.inv at hInv
    change tTarget.hom ≫ (muST.inv ≫ tensorT.inv) = muDT.inv
    exact (Iso.inv_comp_eq tTarget.symm).2 hInv.symm
  change muDS ≪≫ (mappedD ≪≫ muDT.symm) =
    tensorS ≪≫ ((muSS ≪≫ (mappedS ≪≫ muST.symm)) ≪≫ tensorT.symm)
  exact (congrArg (fun z => muDS ≪≫ (mappedD ≪≫ z)) hTarget.symm).trans
    ((congrArg (fun z => muDS ≪≫ z)
      (Iso.trans_assoc mappedD tTarget (muST.symm ≪≫ tensorT.symm)).symm).trans
      ((congrArg (fun z => muDS ≪≫ (z ≪≫ (muST.symm ≪≫ tensorT.symm))) hNat).trans
        (((congrArg (fun z => muDS ≪≫ z)
          (Iso.trans_assoc tSource mappedS (muST.symm ≪≫ tensorT.symm))).trans
            (Iso.trans_assoc muDS tSource (mappedS ≪≫ (muST.symm ≪≫ tensorT.symm))).symm).trans
          ((congrArg (fun z => z ≪≫ (mappedS ≪≫ (muST.symm ≪≫ tensorT.symm))) hMuS).trans
            ((Iso.trans_assoc tensorS muSS (mappedS ≪≫ (muST.symm ≪≫ tensorT.symm))).trans
              (congrArg (fun z => tensorS ≪≫ z)
                ((congrArg (fun z => muSS ≪≫ z)
                  (Iso.trans_assoc mappedS muST.symm tensorT.symm).symm).trans
                    (Iso.trans_assoc muSS (mappedS ≪≫ muST.symm) tensorT.symm).symm)))))))

theorem capTransportConjugationWordIso_of_mate
    (d s : a ≌ b) (α : d.hom ≅ s.hom)
    {U V U' V' : b ⟶ b} (φ : U ≫ V ≅ U' ≫ V') :
    let β := Bicategory.conjugateIsoEquiv s.adj d.adj α
    conjugationWordIso d U V U' V' φ =
      MonoidalCategory.tensorIso
          (capTransportIsoAt d s α β U) (capTransportIsoAt d s α β V) ≪≫
        (conjugationWordIso s U V U' V' φ ≪≫
          (MonoidalCategory.tensorIso
            (capTransportIsoAt d s α β U')
            (capTransportIsoAt d s α β V')).symm) := by
  dsimp only
  exact capTransportConjugationWordIso d s α
    (Bicategory.conjugateIsoEquiv s.adj d.adj α)
    (conjugateIso_counit_naturality s.adj d.adj α) φ

end CategoryTheory.Bicategory.EndConjugation.CapTransport
