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

public import MathlibExt.CategoryTheory.Bicategory.EndConjugation.Association
public import MathlibExt.CategoryTheory.Bicategory.EndConjugation.CapTransport
public import MathlibExt.CategoryTheory.Bicategory.Pasting.Naturality
import MathlibExt.CategoryTheory.Bicategory.Interchange.Normalized
import MathlibExt.CategoryTheory.Bicategory.Normalize.Using
import Mathlib.Tactic.CategoryTheory.BicategoryCoherence

/-!
# Complete inverse conjugation under adjunction-preserving composition

The original one-step/successive component keeps the chosen composite hom,
inverse, unit and counit. Naturality, both tensorator orientations and complete
conjugation-word comparisons retain every native factor and both selected caps.
-/

public section

noncomputable section

namespace CategoryTheory.Bicategory.EndConjugation

open CategoryTheory Category Bicategory Pseudofunctor MonoidalCategory

/-- Literal structural comparison between one-step and successive inverse conjugation. -/
@[expose]
def invConjugationTransViaAdjunctionRawIso
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) (X : c ⟶ c) :
    (e.hom ≫ f.hom) ≫ (X ≫ (f.inv ≫ e.inv)) ≅
      e.hom ≫ ((f.hom ≫ (X ≫ f.inv)) ≫ e.inv) :=
  (fiveFactorAssociationIso
    e.hom f.hom X f.inv e.inv).symm

/-- Public source of successive inverse conjugation equals its literal spelling. -/
theorem invConjugationTransViaAdjunction_source_eq_raw
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) (X : c ⟶ c) :
    let d := e.transViaAdjunction f
    let Jd := Bicategory.EndConjugation.invConjugationFunctor d
    Jd.obj X =
      (e.hom ≫ f.hom) ≫ (X ≫ (f.inv ≫ e.inv)) := by
  dsimp only [Bicategory.EndConjugation.invConjugationFunctor_obj]
  rw [Bicategory.Equivalence.transViaAdjunction_hom,
    Bicategory.Equivalence.transViaAdjunction_inv]

/-- Public target of successive inverse conjugation equals its literal spelling. -/
theorem invConjugationTransViaAdjunction_target_eq_raw
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) (X : c ⟶ c) :
    let Jf := Bicategory.EndConjugation.invConjugationFunctor f
    let Je := Bicategory.EndConjugation.invConjugationFunctor e
    Je.obj (Jf.obj X) =
      e.hom ≫ ((f.hom ≫ (X ≫ f.inv)) ≫ e.inv) := by
  rfl

/-- Structural comparison between one-step and successive inverse conjugation. -/
@[expose]
noncomputable def invConjugationTransViaAdjunctionIso
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) (X : c ⟶ c) :
    let d := e.transViaAdjunction f
    let Jd := Bicategory.EndConjugation.invConjugationFunctor d
    let Jf := Bicategory.EndConjugation.invConjugationFunctor f
    let Je := Bicategory.EndConjugation.invConjugationFunctor e
    Jd.obj X ≅ Je.obj (Jf.obj X) := by
  dsimp only
  exact rebaseIso
    (invConjugationTransViaAdjunction_source_eq_raw e f X)
    (invConjugationTransViaAdjunction_target_eq_raw e f X)
    (invConjugationTransViaAdjunctionRawIso e f X)

/-- Hom of the public comparison is the raw component, up to endpoint transport. -/
theorem invConjugationTransViaAdjunctionIso_hom_heq
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) (X : c ⟶ c) :
    HEq (invConjugationTransViaAdjunctionIso e f X).hom
      (invConjugationTransViaAdjunctionRawIso e f X).hom := by
  unfold invConjugationTransViaAdjunctionIso
  apply rebaseIso_hom_heq

/-- Literal naturality of the successive inverse-conjugation comparison. -/
private theorem invConjugationTransViaAdjunctionRawIso_naturality
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c)
    {X Y : c ⟶ c} (Γ : X ⟶ Y) :
    ((e.hom ≫ f.hom) ◁ (Γ ▷ (f.inv ≫ e.inv))) ≫
        (invConjugationTransViaAdjunctionRawIso e f Y).hom =
      (invConjugationTransViaAdjunctionRawIso e f X).hom ≫
        e.hom ◁ ((f.hom ◁ (Γ ▷ f.inv)) ▷ e.inv) := by
  let tX := fiveFactorAssociationIso
    e.hom f.hom X f.inv e.inv
  let tY := fiveFactorAssociationIso
    e.hom f.hom Y f.inv e.inv
  let g := (e.hom ≫ f.hom) ◁ (Γ ▷ (f.inv ≫ e.inv))
  let m := e.hom ◁ ((f.hom ◁ (Γ ▷ f.inv)) ▷ e.inv)
  have hNat := fiveFactorAssociationIso_naturality
    e.hom f.hom Γ f.inv e.inv
  dsimp only [invConjugationTransViaAdjunctionRawIso]
  change g ≫ tY.inv = tX.inv ≫ m
  apply (cancel_epi tX.hom).mp
  dsimp only [tX, tY, g, m] at hNat ⊢
  rw [hNat]
  simp only [Iso.hom_inv_id_assoc]

/-- Ordinary naturality of the inverse-conjugation composition comparison. -/
theorem invConjugationTransViaAdjunctionIso_naturality
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c)
    {X Y : c ⟶ c} (Γ : X ⟶ Y) :
    let d := e.transViaAdjunction f
    let Jd := Bicategory.EndConjugation.invConjugationFunctor d
    let Jf := Bicategory.EndConjugation.invConjugationFunctor f
    let Je := Bicategory.EndConjugation.invConjugationFunctor e
    Jd.map Γ ≫
        (invConjugationTransViaAdjunctionIso e f Y).hom =
      (invConjugationTransViaAdjunctionIso e f X).hom ≫
        Je.map (Jf.map Γ) := by
  dsimp only
  unfold invConjugationTransViaAdjunctionIso
  have hdHom :=
    Bicategory.Equivalence.transViaAdjunction_hom e f
  have hdInv :=
    Bicategory.Equivalence.transViaAdjunction_inv e f
  cases hdHom
  cases hdInv
  have hSX :=
    invConjugationTransViaAdjunction_source_eq_raw e f X
  have hTX :=
    invConjugationTransViaAdjunction_target_eq_raw e f X
  have hSY :=
    invConjugationTransViaAdjunction_source_eq_raw e f Y
  have hTY :=
    invConjugationTransViaAdjunction_target_eq_raw e f Y
  cases hSX
  cases hTX
  cases hSY
  cases hTY
  simpa only [rebaseIso, id_eq,
    Bicategory.EndConjugation.invConjugationFunctor_obj,
    Bicategory.EndConjugation.invConjugationFunctor_map,
    Bicategory.Equivalence.transViaAdjunction_hom,
    Bicategory.Equivalence.transViaAdjunction_inv] using
      invConjugationTransViaAdjunctionRawIso_naturality e f Γ

/-- Literal-endpoint tensorator hom of inverse conjugation. -/
@[expose]
def invConjugationMuHom
    {B : Type*} [Bicategory B] {a b : B} (e : a ≌ b)
    (X Y : b ⟶ b) :
    let J := Bicategory.EndConjugation.invConjugationFunctor e
    J.obj X ⊗ J.obj Y ⟶ J.obj (X ⊗ Y) :=
  (Bicategory.EndConjugation.conjugationMuIso e.symm X Y).hom

/-- The composite inverse-μ counit block has one atom for each factor. -/
private theorem invConjugationMuCounit_trans_two
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) (X Y : c ⟶ c) :
    let d := e.transViaAdjunction f
    let dH := e.hom ≫ f.hom
    let dI := f.inv ≫ e.inv
    let tail := Y ≫ dI
    CapTransport.invConjugationMuCounit d X Y =
      dH ◁ X ◁ (CapTransport.transViaAdjunctionCounitFirst e f ▷ tail) ≫
        dH ◁ X ◁
          (CapTransport.transViaAdjunctionCounitSecond e f ▷ tail) := by
  dsimp only [CapTransport.invConjugationMuCounit,
    Bicategory.EndConjugation.CapTransport.invConjugationMuCounit,
    Bicategory.EndConjugation.CapTransport.mixedInvConjugationCounitIso]
  simp only [Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  rw [CapTransport.transViaAdjunction_counit_hom_two]
  simp only [Bicategory.Equivalence.transViaAdjunction_hom,
    Bicategory.Equivalence.transViaAdjunction_inv]
  simp only [Bicategory.comp_whiskerRight,
    Bicategory.whiskerLeft_comp]

/-- Literal structural boundary after the composite inverse-μ entry block. -/
private noncomputable def invConjugationTransTensorQ0Raw
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) (X Y : c ⟶ c) :
    let dH := e.hom ≫ f.hom
    let dI := f.inv ≫ e.inv
    let JfX := f.hom ≫ (X ≫ f.inv)
    let JfY := f.hom ≫ (Y ≫ f.inv)
    dH ≫
        (X ≫ ((dI ≫ dH) ≫ (Y ≫ dI))) ≅
      e.hom ≫
        (JfX ≫
          ((e.inv ≫ e.hom) ≫ (JfY ≫ e.inv))) := by
  dsimp only
  exact BicategoricalCoherence.iso

/-- Structural boundary after the first composite-counit atom. -/
private noncomputable def invConjugationTransTensorQE
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) (X Y : c ⟶ c) :
    let d := e.transViaAdjunction f
    let Jf := Bicategory.EndConjugation.invConjugationFunctor f
    let tail := Y ≫ d.inv
    d.hom ≫ (X ≫ ((f.inv ≫ f.hom) ≫ tail)) ≅
      e.hom ≫
        (Jf.obj X ≫ ((𝟙 b) ≫ (Jf.obj Y ≫ e.inv))) := by
  dsimp only
  simp only [Bicategory.Equivalence.transViaAdjunction_hom,
    Bicategory.Equivalence.transViaAdjunction_inv,
    Bicategory.EndConjugation.invConjugationFunctor_obj]
  exact BicategoricalCoherence.iso

/-- Structural bridge from the outer exit to the inner entry block. -/
private noncomputable def invConjugationTransTensorQF
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) (X Y : c ⟶ c) :
    let d := e.transViaAdjunction f
    let Je := Bicategory.EndConjugation.invConjugationFunctor e
    let tail := Y ≫ d.inv
    d.hom ≫ (X ≫ ((f.inv ≫ f.hom) ≫ tail)) ≅
      Je.obj
        (f.hom ≫
          (X ≫ ((f.inv ≫ f.hom) ≫ (Y ≫ f.inv)))) := by
  dsimp only
  simp only [Bicategory.Equivalence.transViaAdjunction_hom,
    Bicategory.Equivalence.transViaAdjunction_inv,
    Bicategory.EndConjugation.invConjugationFunctor_obj]
  exact BicategoricalCoherence.iso

/-- Structural boundary after the second composite-counit atom. -/
private noncomputable def invConjugationTransTensorQ2
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) (X Y : c ⟶ c) :
    let d := e.transViaAdjunction f
    let Je := Bicategory.EndConjugation.invConjugationFunctor e
    let tail := Y ≫ d.inv
    d.hom ≫ (X ≫ ((𝟙 c) ≫ tail)) ≅
      Je.obj
        (f.hom ≫
          (X ≫ ((𝟙 c) ≫ (Y ≫ f.inv)))) := by
  dsimp only
  simp only [Bicategory.Equivalence.transViaAdjunction_hom,
    Bicategory.Equivalence.transViaAdjunction_inv,
    Bicategory.EndConjugation.invConjugationFunctor_obj]
  exact BicategoricalCoherence.iso

/-- Literal entry compatibility for a composite inverse conjugation. -/
private theorem invConjugationTransTensorRaw_enter
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) (X Y : c ⟶ c) :
    let dH := e.hom ≫ f.hom
    let dI := f.inv ≫ e.inv
    let JfX := f.hom ≫ (X ≫ f.inv)
    let JfY := f.hom ≫ (Y ≫ f.inv)
    let A1 := Bicategory.associator dH (X ≫ dI)
      (dH ≫ Y ≫ dI)
    let A2 := Bicategory.whiskerLeftIso dH
      (Bicategory.associator X dI (dH ≫ Y ≫ dI))
    let A3 := Bicategory.whiskerLeftIso dH
      (Bicategory.whiskerLeftIso X
        (Bicategory.associator dI dH (Y ≫ dI)).symm)
    let B1 := Bicategory.associator e.hom (JfX ≫ e.inv)
      (e.hom ≫ JfY ≫ e.inv)
    let B2 := Bicategory.whiskerLeftIso e.hom
      (Bicategory.associator JfX e.inv
        (e.hom ≫ JfY ≫ e.inv))
    let B3 := Bicategory.whiskerLeftIso e.hom
      (Bicategory.whiskerLeftIso JfX
        (Bicategory.associator e.inv e.hom
          (JfY ≫ e.inv)).symm)
    let rawTX := invConjugationTransViaAdjunctionRawIso e f X
    let rawTY := invConjugationTransViaAdjunctionRawIso e f Y
    let E0 := twoFactorComparisonIso rawTX rawTY
    let E3 := invConjugationTransTensorQ0Raw e f X Y
    (A1.hom ≫ (A2.hom ≫ A3.hom)) ≫ E3.hom =
      E0.hom ≫ (B1.hom ≫ (B2.hom ≫ B3.hom)) := by
  dsimp only
  let A1 := Bicategory.associator (e.hom ≫ f.hom)
    (X ≫ (f.inv ≫ e.inv))
    ((e.hom ≫ f.hom) ≫ Y ≫ f.inv ≫ e.inv)
  let A2 := Bicategory.whiskerLeftIso (e.hom ≫ f.hom)
    (Bicategory.associator X (f.inv ≫ e.inv)
      ((e.hom ≫ f.hom) ≫ Y ≫ f.inv ≫ e.inv))
  let A3 := Bicategory.whiskerLeftIso (e.hom ≫ f.hom)
    (Bicategory.whiskerLeftIso X
      (Bicategory.associator (f.inv ≫ e.inv)
        (e.hom ≫ f.hom) (Y ≫ f.inv ≫ e.inv)).symm)
  let JfX := f.hom ≫ (X ≫ f.inv)
  let JfY := f.hom ≫ (Y ≫ f.inv)
  let B1 := Bicategory.associator e.hom (JfX ≫ e.inv)
    (e.hom ≫ JfY ≫ e.inv)
  let B2 := Bicategory.whiskerLeftIso e.hom
    (Bicategory.associator JfX e.inv
      (e.hom ≫ JfY ≫ e.inv))
  let B3 := Bicategory.whiskerLeftIso e.hom
    (Bicategory.whiskerLeftIso JfX
      (Bicategory.associator e.inv e.hom
        (JfY ≫ e.inv)).symm)
  let rawTX := invConjugationTransViaAdjunctionRawIso e f X
  let rawTY := invConjugationTransViaAdjunctionRawIso e f Y
  let E0 := twoFactorComparisonIso rawTX rawTY
  let E3 := invConjugationTransTensorQ0Raw e f X Y
  let E1 := A1.symm ≪≫ E0 ≪≫ B1
  let E2 := A3 ≪≫ E3 ≪≫ B3.symm
  have h1 : A1.hom ≫ E1.hom =
      E0.hom ≫ B1.hom := by
    dsimp only [E1]
    simp only [Iso.trans_hom, Iso.symm_hom,
      Iso.hom_inv_id_assoc]
  have h2 : A2.hom ≫ E2.hom =
      E1.hom ≫ B2.hom := by
    dsimp only [A1, A2, A3, B1, B2, B3,
      E0, E1, E2, E3, rawTX, rawTY,
      invConjugationTransTensorQ0Raw,
      invConjugationTransViaAdjunctionRawIso,
      fiveFactorAssociationIso]
    simp only [id_eq, Iso.trans_hom, Iso.trans_inv,
      Iso.symm_hom, Iso.symm_inv,
      twoFactorComparisonIso_hom,
      Bicategory.whiskerLeftIso_hom,
      Bicategory.whiskerLeftIso_inv]
    bicategory_coherence
  have h3 : A3.hom ≫ E3.hom =
      E2.hom ≫ B3.hom := by
    dsimp only [E2]
    simp only [Iso.trans_hom, Iso.symm_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  calc
    (A1.hom ≫ (A2.hom ≫ A3.hom)) ≫ E3.hom =
        A1.hom ≫ (A2.hom ≫ (A3.hom ≫ E3.hom)) := by
          simp only [Category.assoc]
    _ = A1.hom ≫ (A2.hom ≫ (E2.hom ≫ B3.hom)) := by
          rw [h3]
    _ = A1.hom ≫ ((A2.hom ≫ E2.hom) ≫ B3.hom) := by
          simp only [Category.assoc]
    _ = A1.hom ≫ ((E1.hom ≫ B2.hom) ≫ B3.hom) := by
          rw [h2]
    _ = (A1.hom ≫ E1.hom) ≫
        (B2.hom ≫ B3.hom) := by
          simp only [Category.assoc]
    _ = (E0.hom ≫ B1.hom) ≫
        (B2.hom ≫ B3.hom) := by
          rw [h1]
    _ = E0.hom ≫
        (B1.hom ≫ (B2.hom ≫ B3.hom)) := by
          simp only [Category.assoc]

/-- Structural bridge between the two composite counit atoms. -/
private theorem invConjugationTransTensor_bridge
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) (X Y : c ⟶ c) :
    let Je := Bicategory.EndConjugation.invConjugationFunctor e
    let Jf := Bicategory.EndConjugation.invConjugationFunctor f
    let qE := invConjugationTransTensorQE e f X Y
    let qF := invConjugationTransTensorQF e f X Y
    qE.inv ≫ qF.hom =
      CapTransport.invConjugationMuExit e (Jf.obj X) (Jf.obj Y) ≫
        Je.map (CapTransport.invConjugationMuEnter f X Y) := by
  dsimp only
  simp only [id_eq,
    invConjugationTransTensorQE,
    invConjugationTransTensorQF,
    CapTransport.invConjugationMuEnter,
    CapTransport.invConjugationMuExit,
    Bicategory.Equivalence.transViaAdjunction_hom,
    Bicategory.Equivalence.transViaAdjunction_inv,
    Bicategory.EndConjugation.invConjugationFunctor_obj,
    Bicategory.EndConjugation.invConjugationFunctor_map,
    Bicategory.EndConjugation.CapTransport.invConjugationMuEnter,
    Bicategory.EndConjugation.CapTransport.mixedInvConjugationEnterIso,
    Bicategory.EndConjugation.CapTransport.invConjugationMuExit,
    Bicategory.EndConjugation.CapTransport.mixedInvConjugationExitIso,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom,
    Bicategory.whiskerLeftIso_inv, Bicategory.whiskerRightIso_inv]
  dsimp (config := { failIfUnchanged := false }) only
  bicat_normalize

/-- Second counit atom in the composite inverse-conjugation tensorator. -/
private theorem invConjugationTransTensor_f
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) (X Y : c ⟶ c) :
    let dH := e.hom ≫ f.hom
    let dI := f.inv ≫ e.inv
    let tail := Y ≫ dI
    let Je := Bicategory.EndConjugation.invConjugationFunctor e
    let qF := invConjugationTransTensorQF e f X Y
    let q2 := invConjugationTransTensorQ2 e f X Y
    qF.inv ≫
        (dH ◁ X ◁
          (CapTransport.transViaAdjunctionCounitSecond e f ▷ tail)) ≫
        q2.hom =
      Je.map (CapTransport.invConjugationMuCounit f X Y) := by
  dsimp only
  simp only [id_eq,
    invConjugationTransTensorQF,
    invConjugationTransTensorQ2,
    CapTransport.invConjugationMuCounit,
    CapTransport.transViaAdjunctionCounitSecond,
    Bicategory.Equivalence.transViaAdjunction_hom,
    Bicategory.Equivalence.transViaAdjunction_inv,
    Bicategory.EndConjugation.invConjugationFunctor_obj,
    Bicategory.EndConjugation.invConjugationFunctor_map,
    Bicategory.EndConjugation.CapTransport.invConjugationMuCounit,
    Bicategory.EndConjugation.CapTransport.mixedInvConjugationCounitIso,
    Bicategory.EndConjugation.CapTransport.transViaAdjunctionCounitSecond]
  bicat_normalize

/-- Literal entry cell of an inverse-conjugation tensorator. -/
private def invConjugationMuEnterRaw
    {B : Type*} [Bicategory B] {a b : B}
    (h : a ⟶ b) (i : b ⟶ a) (X Y : b ⟶ b) :
    (h ≫ (X ≫ i)) ≫ (h ≫ (Y ≫ i)) ⟶
      h ≫ (X ≫ ((i ≫ h) ≫ (Y ≫ i))) :=
  (Bicategory.associator h (X ≫ i) (h ≫ Y ≫ i)).hom ≫
    h ◁ (Bicategory.associator X i (h ≫ Y ≫ i)).hom ≫
    h ◁ X ◁ (Bicategory.associator i h (Y ≫ i)).inv

/-- Literal exit cell of an inverse-conjugation tensorator. -/
private def invConjugationMuExitRaw
    {B : Type*} [Bicategory B] {a b : B}
    (h : a ⟶ b) (i : b ⟶ a) (X Y : b ⟶ b) :
    h ≫ (X ≫ ((𝟙 b) ≫ (Y ≫ i))) ⟶
      h ≫ ((X ≫ Y) ≫ i) :=
  h ◁ X ◁ (Bicategory.leftUnitor (Y ≫ i)).hom ≫
    h ◁ (Bicategory.associator X Y i).inv

/-- Insert two boundaries with a common source into a literal word. -/
private theorem fourFactor_insert_sameSource_right
    {C : Type*} [Category C]
    {A B D E T U V : C}
    (f0 : A ⟶ B) (f1 : B ⟶ D)
    (f2 : D ⟶ E) (f3 : E ⟶ T)
    (i : D ≅ U) (j : D ≅ V) :
    f0 ≫ (f1 ≫ (f2 ≫ f3)) =
      (f0 ≫ (f1 ≫ i.hom)) ≫
        ((i.inv ≫ j.hom) ≫
          (j.inv ≫ (f2 ≫ f3))) := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Insert two successive boundaries into a five-factor literal word. -/
private theorem fiveFactor_insert_right
    {C : Type*} [Category C]
    {A B D E F T U V : C}
    (f0 : A ⟶ B) (f1 : B ⟶ D) (f2 : D ⟶ E)
    (f3 : E ⟶ F) (f4 : F ⟶ T)
    (i : B ≅ U) (j : E ≅ V) :
    f0 ≫ (f1 ≫ (f2 ≫ (f3 ≫ f4))) =
      f0 ≫
        (i.hom ≫
          ((i.inv ≫ (f1 ≫ (f2 ≫ j.hom))) ≫
            (j.inv ≫ (f3 ≫ f4)))) := by
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- Regroup the six target factors around the two tensorator exits. -/
private theorem sixFactor_regroup
    {C : Type*} [Category C]
    {A B D E F G T : C}
    (f0 : A ⟶ B) (f1 : B ⟶ D) (f2 : D ⟶ E)
    (f3 : E ⟶ F) (f4 : F ⟶ G) (f5 : G ⟶ T) :
    (f0 ≫ (f1 ≫ f2)) ≫ (f3 ≫ (f4 ≫ f5)) =
      f0 ≫ (f1 ≫ ((f2 ≫ f3) ≫ (f4 ≫ f5))) := by
  simp only [Category.assoc]

/-- Packed literal tensor compatibility for successive inverse conjugation. -/
private theorem invConjugationTransViaAdjunctionRaw_tensor_hom
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) (X Y : c ⟶ c) :
    let dH := e.hom ≫ f.hom
    let dI := f.inv ≫ e.inv
    let tail := Y ≫ dI
    let JfX := f.hom ≫ (X ≫ f.inv)
    let JfY := f.hom ≫ (Y ≫ f.inv)
    let rawTX := invConjugationTransViaAdjunctionRawIso e f X
    let rawTY := invConjugationTransViaAdjunctionRawIso e f Y
    let rawTXY := invConjugationTransViaAdjunctionRawIso e f (X ≫ Y)
    let E0 := twoFactorComparisonIso rawTX rawTY
    let LE := dH ◁ X ◁
      (CapTransport.transViaAdjunctionCounitFirst e f ▷ tail)
    let LF := dH ◁ X ◁
      (CapTransport.transViaAdjunctionCounitSecond e f ▷ tail)
    E0.hom ≫
        ((Bicategory.EndConjugation.conjugationMuIso e.symm
          JfX JfY).hom ≫
          (Bicategory.EndConjugation.invConjugationFunctor e).map
            (Bicategory.EndConjugation.conjugationMuIso
              f.symm X Y).hom) =
      invConjugationMuEnterRaw dH dI X Y ≫
        (LE ≫ (LF ≫
          (invConjugationMuExitRaw dH dI X Y ≫ rawTXY.hom))) := by
  dsimp only
  have hdHom := Bicategory.Equivalence.transViaAdjunction_hom e f
  have hdInv := Bicategory.Equivalence.transViaAdjunction_inv e f
  cases hdHom
  cases hdInv
  let dH := e.hom ≫ f.hom
  let dI := f.inv ≫ e.inv
  let tail := Y ≫ dI
  let JfX := f.hom ≫ (X ≫ f.inv)
  let JfY := f.hom ≫ (Y ≫ f.inv)
  let Je := Bicategory.EndConjugation.invConjugationFunctor e
  let rawTX := invConjugationTransViaAdjunctionRawIso e f X
  let rawTY := invConjugationTransViaAdjunctionRawIso e f Y
  let rawTXY := invConjugationTransViaAdjunctionRawIso e f (X ≫ Y)
  let E0 := twoFactorComparisonIso rawTX rawTY
  let q0 := invConjugationTransTensorQ0Raw e f X Y
  let qE := invConjugationTransTensorQE e f X Y
  let qF := invConjugationTransTensorQF e f X Y
  let q2 := invConjugationTransTensorQ2 e f X Y
  let LEnter := invConjugationMuEnterRaw dH dI X Y
  let LE := dH ◁ X ◁
    (CapTransport.transViaAdjunctionCounitFirst e f ▷ tail)
  let LF := dH ◁ X ◁
    (CapTransport.transViaAdjunctionCounitSecond e f ▷ tail)
  let LExit := invConjugationMuExitRaw dH dI X Y
  let REnter := CapTransport.invConjugationMuEnter e JfX JfY
  let RE := CapTransport.invConjugationMuCounit e JfX JfY
  let RBridge := CapTransport.invConjugationMuExit e JfX JfY ≫
    Je.map (CapTransport.invConjugationMuEnter f X Y)
  let RF := Je.map (CapTransport.invConjugationMuCounit f X Y)
  let RExit := Je.map (CapTransport.invConjugationMuExit f X Y)
  have hEnter : LEnter ≫ q0.hom = E0.hom ≫ REnter := by
    dsimp only [LEnter, q0, E0, REnter, JfX, JfY, dH, dI,
      rawTX, rawTY]
    simpa only [invConjugationMuEnterRaw, CapTransport.invConjugationMuEnter,
      Bicategory.EndConjugation.CapTransport.invConjugationMuEnter,
      Bicategory.EndConjugation.CapTransport.mixedInvConjugationEnterIso,
      Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Iso.symm_hom,
      Category.assoc] using
        invConjugationTransTensorRaw_enter e f X Y
  have hE : q0.inv ≫ (LE ≫ qE.hom) = RE := by
    dsimp only [q0, LE, qE, RE, dH, dI, tail, JfX, JfY]
    simp only [id_eq, invConjugationTransTensorQ0Raw,
      invConjugationTransTensorQE, CapTransport.invConjugationMuCounit,
      CapTransport.transViaAdjunctionCounitFirst,
      Bicategory.Equivalence.transViaAdjunction_hom,
      Bicategory.Equivalence.transViaAdjunction_inv,
      Bicategory.EndConjugation.invConjugationFunctor_obj,
    Bicategory.EndConjugation.CapTransport.invConjugationMuCounit,
    Bicategory.EndConjugation.CapTransport.mixedInvConjugationCounitIso,
    Bicategory.EndConjugation.CapTransport.transViaAdjunctionCounitFirst]
    bicat_normalize
  have hBridge : qE.inv ≫ qF.hom = RBridge := by
    dsimp only [qE, qF, RBridge, JfX, JfY, Je]
    simpa only [Bicategory.Equivalence.transViaAdjunction_hom,
      Bicategory.Equivalence.transViaAdjunction_inv,
      Bicategory.EndConjugation.invConjugationFunctor_obj] using
        invConjugationTransTensor_bridge e f X Y
  have hF : qF.inv ≫ (LF ≫ q2.hom) = RF := by
    dsimp only [qF, LF, q2, RF, dH, dI, tail, Je]
    simpa only [Bicategory.Equivalence.transViaAdjunction_hom,
      Bicategory.Equivalence.transViaAdjunction_inv] using
        invConjugationTransTensor_f e f X Y
  have hExit : q2.inv ≫ (LExit ≫ rawTXY.hom) = RExit := by
    dsimp only [q2, LExit, rawTXY, RExit, dH, dI, Je]
    simp only [id_eq, invConjugationTransTensorQ2,
      invConjugationMuExitRaw, CapTransport.invConjugationMuExit,
      invConjugationTransViaAdjunctionRawIso,
      fiveFactorAssociationIso,
      Iso.symm_hom, Iso.trans_inv, Iso.symm_inv,
      Bicategory.whiskerLeftIso_inv,
      Bicategory.Equivalence.transViaAdjunction_hom,
      Bicategory.Equivalence.transViaAdjunction_inv,
      Bicategory.EndConjugation.invConjugationFunctor_obj,
      Bicategory.EndConjugation.invConjugationFunctor_map,
    Bicategory.EndConjugation.CapTransport.invConjugationMuExit,
    Bicategory.EndConjugation.CapTransport.mixedInvConjugationExitIso]
    bicategory_coherence
  let centralSplit :=
    (q0.inv ≫ (LE ≫ qE.hom)) ≫
      ((qE.inv ≫ qF.hom) ≫ (qF.inv ≫ (LF ≫ q2.hom)))
  have hCentral : q0.inv ≫ (LE ≫ (LF ≫ q2.hom)) =
      RE ≫ (RBridge ≫ RF) := by
    rw [show q0.inv ≫ (LE ≫ (LF ≫ q2.hom)) = centralSplit by
      dsimp only [centralSplit]
      exact fourFactor_insert_sameSource_right
        q0.inv LE LF q2.hom qE qF]
    dsimp only [centralSplit]
    rw [hE, hBridge, hF]
    rfl
  let split := LEnter ≫
    (q0.hom ≫
      ((q0.inv ≫ (LE ≫ (LF ≫ q2.hom))) ≫
        (q2.inv ≫ (LExit ≫ rawTXY.hom))))
  have hInsert : LEnter ≫ (LE ≫ (LF ≫ (LExit ≫ rawTXY.hom))) =
      split := by
    dsimp only [split]
    exact fiveFactor_insert_right
      LEnter LE LF LExit rawTXY.hom q0 q2
  have hMapF := congrArg Je.map
    (CapTransport.invConjugationMuIso_hom_three f X Y)
  have hMapF' : Je.map
      (Bicategory.EndConjugation.conjugationMuIso f.symm X Y).hom =
      Je.map (CapTransport.invConjugationMuEnter f X Y) ≫
        (Je.map (CapTransport.invConjugationMuCounit f X Y) ≫
          Je.map (CapTransport.invConjugationMuExit f X Y)) := by
    simp only [Bicategory.EndConjugation.conjugationFunctor_obj,
      Bicategory.Equivalence.symm_hom,
      Bicategory.Equivalence.symm_inv, tensorObj_def] at hMapF ⊢
    rw [hMapF, Functor.map_comp, Functor.map_comp]
  have hMuE := CapTransport.invConjugationMuIso_hom_three e JfX JfY
  have hRightBlocks := (congrArg
    (fun k => k ≫ Je.map
      (Bicategory.EndConjugation.conjugationMuIso f.symm X Y).hom) hMuE).trans
    (congrArg
      (fun k => (REnter ≫ (RE ≫ CapTransport.invConjugationMuExit e JfX JfY)) ≫ k)
      hMapF')
  have hRight :
      (Bicategory.EndConjugation.conjugationMuIso e.symm
          JfX JfY).hom ≫
          Je.map (Bicategory.EndConjugation.conjugationMuIso
            f.symm X Y).hom =
        REnter ≫ (RE ≫ (RBridge ≫ (RF ≫ RExit))) := by
    simp only [JfX, JfY,
      Bicategory.EndConjugation.conjugationFunctor_obj,
      Bicategory.Equivalence.symm_hom,
      Bicategory.Equivalence.symm_inv, tensorObj_def] at hRightBlocks ⊢
    change
      (Bicategory.EndConjugation.conjugationMuIso e.symm
          (f.hom ≫ (X ≫ f.inv))
          (f.hom ≫ (Y ≫ f.inv))).hom ≫
          Je.map (Bicategory.EndConjugation.conjugationMuIso
            f.symm X Y).hom =
        (CapTransport.invConjugationMuEnter e (f.hom ≫ (X ≫ f.inv))
          (f.hom ≫ (Y ≫ f.inv)) ≫
          (CapTransport.invConjugationMuCounit e (f.hom ≫ (X ≫ f.inv))
            (f.hom ≫ (Y ≫ f.inv)) ≫
            CapTransport.invConjugationMuExit e (f.hom ≫ (X ≫ f.inv))
              (f.hom ≫ (Y ≫ f.inv)))) ≫
          (Je.map (CapTransport.invConjugationMuEnter f X Y) ≫
            (Je.map (CapTransport.invConjugationMuCounit f X Y) ≫
              Je.map (CapTransport.invConjugationMuExit f X Y))) at hRightBlocks
    change
      (Bicategory.EndConjugation.conjugationMuIso e.symm
          (f.hom ≫ (X ≫ f.inv))
          (f.hom ≫ (Y ≫ f.inv))).hom ≫
          Je.map (Bicategory.EndConjugation.conjugationMuIso
            f.symm X Y).hom =
        CapTransport.invConjugationMuEnter e (f.hom ≫ (X ≫ f.inv))
          (f.hom ≫ (Y ≫ f.inv)) ≫
          (RE ≫ (RBridge ≫ (RF ≫ RExit)))
    rw [hRightBlocks]
    dsimp only [REnter, RE, RBridge, RF, RExit]
    exact sixFactor_regroup _ _ _ _ _ _
  have hTail :
      (q0.inv ≫ (LE ≫ (LF ≫ q2.hom))) ≫
          (q2.inv ≫ (LExit ≫ rawTXY.hom)) =
        (RE ≫ (RBridge ≫ RF)) ≫ RExit := by
    rw [hCentral, hExit]
    rfl
  have hSplit : split =
      E0.hom ≫ (REnter ≫
        ((q0.inv ≫ (LE ≫ (LF ≫ q2.hom))) ≫
          (q2.inv ≫ (LExit ≫ rawTXY.hom)))) := by
    dsimp only [split]
    rw [reassoc_of% hEnter]
  have hExpanded : split =
      E0.hom ≫
        (REnter ≫ (RE ≫ (RBridge ≫ (RF ≫ RExit)))) := by
    rw [hSplit, hTail]
    dsimp only [REnter]
    simp only [Category.assoc]
    rfl
  have hRightPrefix := congrArg (fun k => E0.hom ≫ k) hRight
  simp only [JfX, JfY,
    Bicategory.EndConjugation.conjugationFunctor_obj,
    Bicategory.Equivalence.symm_hom,
    Bicategory.Equivalence.symm_inv,
    tensorObj_def] at hRightPrefix ⊢
  rw [hRightPrefix]
  rw [← hExpanded]
  exact hInsert.symm

/-- Hom compatibility of inverse-conjugation tensorators with composition. -/
theorem invConjugationTransViaAdjunctionIso_tensor_hom
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) (X Y : c ⟶ c) :
    let d := e.transViaAdjunction f
    let Je := Bicategory.EndConjugation.invConjugationFunctor e
    let Jf := Bicategory.EndConjugation.invConjugationFunctor f
    let tX := invConjugationTransViaAdjunctionIso e f X
    let tY := invConjugationTransViaAdjunctionIso e f Y
    let tXY := invConjugationTransViaAdjunctionIso e f (X ≫ Y)
    (Bicategory.EndConjugation.conjugationMuIso
        d.symm X Y).hom ≫ tXY.hom =
      (MonoidalCategory.tensorIso tX tY).hom ≫
        ((Bicategory.EndConjugation.conjugationMuIso e.symm
          (Jf.obj X) (Jf.obj Y)).hom ≫
          Je.map (Bicategory.EndConjugation.conjugationMuIso
            f.symm X Y).hom) := by
  dsimp only
  unfold invConjugationTransViaAdjunctionIso
  have hdHom := Bicategory.Equivalence.transViaAdjunction_hom e f
  have hdInv := Bicategory.Equivalence.transViaAdjunction_inv e f
  cases hdHom
  cases hdInv
  have hsX := invConjugationTransViaAdjunction_source_eq_raw e f X
  have htX := invConjugationTransViaAdjunction_target_eq_raw e f X
  have hsY := invConjugationTransViaAdjunction_source_eq_raw e f Y
  have htY := invConjugationTransViaAdjunction_target_eq_raw e f Y
  have hsXY :=
    invConjugationTransViaAdjunction_source_eq_raw e f (X ≫ Y)
  have htXY :=
    invConjugationTransViaAdjunction_target_eq_raw e f (X ≫ Y)
  cases hsX
  cases htX
  cases hsY
  cases htY
  cases hsXY
  cases htXY
  simp only [rebaseIso]
  let rawTX := invConjugationTransViaAdjunctionRawIso e f X
  let rawTY := invConjugationTransViaAdjunctionRawIso e f Y
  let rawTXY := invConjugationTransViaAdjunctionRawIso e f (X ≫ Y)
  change
    (Bicategory.EndConjugation.conjugationMuIso
        (e.transViaAdjunction f).symm X Y).hom ≫ rawTXY.hom =
      (MonoidalCategory.tensorIso rawTX rawTY).hom ≫
        ((Bicategory.EndConjugation.conjugationMuIso e.symm
          (f.hom ≫ (X ≫ f.inv))
          (f.hom ≫ (Y ≫ f.inv))).hom ≫
          (Bicategory.EndConjugation.invConjugationFunctor e).map
            (Bicategory.EndConjugation.conjugationMuIso
              f.symm X Y).hom)
  rw [CapTransport.invConjugationMuIso_hom_three (e.transViaAdjunction f) X Y]
  rw [invConjugationMuCounit_trans_two e f X Y]
  simp only [Bicategory.EndConjugation.conjugationFunctor_obj,
    Bicategory.EndConjugation.invConjugationFunctor_obj,
    Bicategory.Equivalence.symm_hom,
    Bicategory.Equivalence.symm_inv,
    Bicategory.Equivalence.transViaAdjunction_hom,
    Bicategory.Equivalence.transViaAdjunction_inv,
    tensorObj_def, CapTransport.invConjugationMuEnter,
    CapTransport.invConjugationMuExit, Category.assoc,
    Bicategory.EndConjugation.CapTransport.invConjugationMuEnter,
    Bicategory.EndConjugation.CapTransport.mixedInvConjugationEnterIso,
    Bicategory.EndConjugation.CapTransport.invConjugationMuExit,
    Bicategory.EndConjugation.CapTransport.mixedInvConjugationExitIso]
  rw [Bicategory.tensorIso_eq_twoFactorComparisonIso]
  simpa only [rawTX, rawTY, rawTXY,
    invConjugationMuEnterRaw,
    invConjugationMuExitRaw,
    Bicategory.EndConjugation.conjugationFunctor_obj,
    Bicategory.EndConjugation.invConjugationFunctor_obj,
    Bicategory.Equivalence.symm_hom,
    Bicategory.Equivalence.symm_inv,
    tensorObj_def, Iso.trans_hom, Iso.symm_hom,
    Bicategory.whiskerLeftIso_hom,
    Category.assoc] using
      (invConjugationTransViaAdjunctionRaw_tensor_hom
        e f X Y).symm

/-- Tensor compatibility of the comparison for successive inverse conjugation. -/
theorem invConjugationTransViaAdjunctionIso_tensor
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c) (X Y : c ⟶ c) :
    Bicategory.EndConjugation.conjugationMuIso
        (e.transViaAdjunction f).symm X Y ≪≫
        invConjugationTransViaAdjunctionIso e f (X ≫ Y) =
      MonoidalCategory.tensorIso
          (invConjugationTransViaAdjunctionIso e f X)
          (invConjugationTransViaAdjunctionIso e f Y) ≪≫
        Bicategory.EndConjugation.conjugationMuIso e.symm
          ((Bicategory.EndConjugation.invConjugationFunctor f).obj X)
          ((Bicategory.EndConjugation.invConjugationFunctor f).obj Y) ≪≫
        (Bicategory.EndConjugation.invConjugationFunctor e).mapIso
          (Bicategory.EndConjugation.conjugationMuIso f.symm X Y) := by
  apply Iso.ext
  change
    (Bicategory.EndConjugation.conjugationMuIso
        (e.transViaAdjunction f).symm X Y).hom ≫
        (invConjugationTransViaAdjunctionIso e f (X ≫ Y)).hom =
      (MonoidalCategory.tensorIso
        (invConjugationTransViaAdjunctionIso e f X)
        (invConjugationTransViaAdjunctionIso e f Y)).hom ≫
        ((Bicategory.EndConjugation.conjugationMuIso e.symm
          ((Bicategory.EndConjugation.invConjugationFunctor f).obj X)
          ((Bicategory.EndConjugation.invConjugationFunctor f).obj Y)).hom ≫
          (Bicategory.EndConjugation.invConjugationFunctor e).map
            (Bicategory.EndConjugation.conjugationMuIso
              f.symm X Y).hom)
  exact invConjugationTransViaAdjunctionIso_tensor_hom e f X Y

/-- A complete conjugation word for a composite equivalence is the corresponding
successive-conjugation word, up to the canonical component Isos. -/
theorem comparisonConjugationWord_transViaAdjunction
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c)
    {U V U' V' : c ⟶ c} (φ : U ≫ V ⟶ U' ≫ V') :
    let d := e.transViaAdjunction f
    let tU := invConjugationTransViaAdjunctionIso e f U
    let tV := invConjugationTransViaAdjunctionIso e f V
    let tU' := invConjugationTransViaAdjunctionIso e f U'
    let tV' := invConjugationTransViaAdjunctionIso e f V'
    EndConjugation.conjugationWord d U V U' V' φ =
      (MonoidalCategory.tensorIso tU tV).hom ≫
        (EndConjugation.conjugationWord e
          ((Bicategory.EndConjugation.invConjugationFunctor f).obj U)
          ((Bicategory.EndConjugation.invConjugationFunctor f).obj V)
          ((Bicategory.EndConjugation.invConjugationFunctor f).obj U')
          ((Bicategory.EndConjugation.invConjugationFunctor f).obj V')
          (EndConjugation.conjugationWord f U V U' V' φ) ≫
        (MonoidalCategory.tensorIso tU' tV').inv) := by
  dsimp only
  let d := e.transViaAdjunction f
  let Jd := Bicategory.EndConjugation.invConjugationFunctor d
  let Je := Bicategory.EndConjugation.invConjugationFunctor e
  let Jf := Bicategory.EndConjugation.invConjugationFunctor f
  let tU := invConjugationTransViaAdjunctionIso e f U
  let tV := invConjugationTransViaAdjunctionIso e f V
  let tU' := invConjugationTransViaAdjunctionIso e f U'
  let tV' := invConjugationTransViaAdjunctionIso e f V'
  let tS := invConjugationTransViaAdjunctionIso e f (U ≫ V)
  let tT := invConjugationTransViaAdjunctionIso e f (U' ≫ V')
  let μdS := Bicategory.EndConjugation.conjugationMuIso d.symm U V
  let μdT := Bicategory.EndConjugation.conjugationMuIso d.symm U' V'
  let μeS := Bicategory.EndConjugation.conjugationMuIso e.symm
    (Jf.obj U) (Jf.obj V)
  let μeT := Bicategory.EndConjugation.conjugationMuIso e.symm
    (Jf.obj U') (Jf.obj V')
  let μfS := Bicategory.EndConjugation.conjugationMuIso f.symm U V
  let μfT := Bicategory.EndConjugation.conjugationMuIso f.symm U' V'
  let tensorS := MonoidalCategory.tensorIso tU tV
  let tensorT := MonoidalCategory.tensorIso tU' tV'
  have hSource0 :=
    invConjugationTransViaAdjunctionIso_tensor_hom e f U V
  have hSource : μdS.hom ≫ tS.hom =
      tensorS.hom ≫ (μeS.hom ≫ Je.map μfS.hom) := by
    simpa only [d, Jd, Je, Jf, tU, tV, tS,
      μdS, μeS, μfS, tensorS,
      Functor.mapIso_hom] using hSource0
  have hTarget0 := congrArg Iso.inv
    (invConjugationTransViaAdjunctionIso_tensor e f U' V')
  have hTarget : tT.inv ≫ μdT.inv =
      (Je.map μfT.inv ≫ μeT.inv) ≫ tensorT.inv := by
    set_option backward.isDefEq.respectTransparency false in
    set_option backward.isDefEq.respectTransparency.types false in
      simp only [Iso.trans_inv] at hTarget0
      change tT.inv ≫ μdT.inv =
        ((Je.mapIso μfT).inv ≫ μeT.inv) ≫ tensorT.inv at hTarget0
      simpa only [Functor.mapIso_inv,
        Category.assoc] using hTarget0
  have hNat := invConjugationTransViaAdjunctionIso_naturality e f φ
  have hNat' : Jd.map φ ≫ tT.hom =
      tS.hom ≫ Je.map (Jf.map φ) := by
    simpa only [d, Jd, Je, Jf, tS, tT] using hNat
  have hInsert : μdS.hom ≫ (Jd.map φ ≫ μdT.inv) =
      μdS.hom ≫
        (Jd.map φ ≫ (tT.hom ≫ (tT.inv ≫ μdT.inv))) := by
    set_option backward.isDefEq.respectTransparency false in
    set_option backward.isDefEq.respectTransparency.types false in
      simp only [Iso.hom_inv_id_assoc]
  have hMapAll : Je.map μfS.hom ≫
      (Je.map (Jf.map φ) ≫ Je.map μfT.inv) =
      Je.map (μfS.hom ≫ (Jf.map φ ≫ μfT.inv)) := by
    calc
      _ = Je.map μfS.hom ≫
          Je.map (Jf.map φ ≫ μfT.inv) :=
        congrArg (fun k => Je.map μfS.hom ≫ k)
          (Je.map_comp _ _).symm
      _ = _ := (Je.map_comp _ _).symm
  set_option backward.isDefEq.respectTransparency false in
  set_option backward.isDefEq.respectTransparency.types false in
    unfold EndConjugation.conjugationWord
    change μdS.hom ≫ (Jd.map φ ≫ μdT.inv) =
      tensorS.hom ≫
        ((μeS.hom ≫
          (Je.map (μfS.hom ≫ (Jf.map φ ≫ μfT.inv)) ≫
            μeT.inv)) ≫ tensorT.inv)
    rw [hInsert]
    simp only [Category.assoc]
    rw [reassoc_of% hNat']
    rw [reassoc_of% hSource]
    rw [hTarget]
    have hFinal := congrArg
      (fun k => tensorS.hom ≫
        (μeS.hom ≫ (k ≫ (μeT.inv ≫ tensorT.inv)))) hMapAll
    simpa only [Category.assoc] using hFinal

/-- Whole-Iso form of complete-word compatibility with an
adjunction-preserving composite equivalence. -/
theorem comparisonConjugationWordIso_transViaAdjunction
    {B : Type*} [Bicategory B] {a b c : B}
    (e : a ≌ b) (f : b ≌ c)
    {U V U' V' : c ⟶ c} (phi : U ≫ V ≅ U' ≫ V') :
    let d := e.transViaAdjunction f
    let Jf := Bicategory.EndConjugation.invConjugationFunctor f
    let tU := invConjugationTransViaAdjunctionIso e f U
    let tV := invConjugationTransViaAdjunctionIso e f V
    let tU' := invConjugationTransViaAdjunctionIso e f U'
    let tV' := invConjugationTransViaAdjunctionIso e f V'
    EndConjugation.conjugationWordIso d U V U' V' phi =
      MonoidalCategory.tensorIso tU tV ≪≫
        (EndConjugation.conjugationWordIso e
          (Jf.obj U) (Jf.obj V) (Jf.obj U') (Jf.obj V')
          (EndConjugation.conjugationWordIso f U V U' V' phi) ≪≫
        (MonoidalCategory.tensorIso tU' tV').symm) := by
  dsimp only
  apply Iso.ext
  simpa only [EndConjugation.conjugationWordIso_hom,
    Iso.trans_hom, Iso.symm_hom] using
      (comparisonConjugationWord_transViaAdjunction e f phi.hom)

end CategoryTheory.Bicategory.EndConjugation
