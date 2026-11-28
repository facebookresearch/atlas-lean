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


public import MathlibExt.Algebra.Homology.PartialTotalSecondPage.Connecting

/-!
# Signed rows and second-page vertical homology

A horizontal sign twist identifies the first page with the ordinary vertical-homology
complex. Restriction homology and the canonical page transition give the second-page
isomorphism with horizontal homology of vertical homology.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

noncomputable section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.ComposableArrows

universe v u

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]

variable (B : HomologicalComplex₂ C (ComplexShape.down ℕ)
  (ComplexShape.down ℕ))

local notation "core" =>
  CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat

open PartialTotalSecondPageInternal

/-- Vertical homology with the first-page horizontal sign.

For fixed natural `q`, this horizontal chain complex has term `H_q(B.X p)` in degree `p` and
differential `ε(q) • H_q(B.d p p')`, where `ε(q) = (ComplexShape.down ℕ).ε q = (-1 : ℤˣ)^q`.
The sign acts on morphisms in the preadditive structure of the abelian category. -/
noncomputable def signedVerticalHomologyComplex (q : ℕ) :
    ChainComplex C ℕ where
  X p := (B.verticalHomologyComplex q).X p
  d p p' := (ComplexShape.down ℕ).ε q •
    (B.verticalHomologyComplex q).d p p'
  shape p p' h := by
    rw [HomologicalComplex.shape _ _ _ h, smul_zero]
  d_comp_d' p p' p'' hp hp' := by
    simp only [Linear.units_smul_comp, Linear.comp_units_smul,
      HomologicalComplex.d_comp_d, smul_zero]

/-- Terms of the signed vertical-homology complex.

The degree-`p` object of `B.signedVerticalHomologyComplex q` is `H_q(B.X p)`. -/
@[simp]
theorem signedVerticalHomologyComplex_X (p q : ℕ) :
    (B.signedVerticalHomologyComplex q).X p = (B.X p).homology q :=
  rfl

/-- Differential of the signed vertical-homology complex.

For natural `p`, `p'`, and `q`, the differential from degree `p` to `p'` is `ε(q) •
HomologicalComplex.homologyMap (B.d p p') q`, with `ε(q) = (-1 : ℤˣ)^q`. -/
@[simp]
theorem signedVerticalHomologyComplex_d (p p' q : ℕ) :
    (B.signedVerticalHomologyComplex q).d p p' =
      (ComplexShape.down ℕ).ε q •
        HomologicalComplex.homologyMap (B.d p p') q :=
  rfl

/-- Removing the constant first-page horizontal sign.

The signed vertical-homology complex at `q` is isomorphic to the ordinary horizontal complex
`B.verticalHomologyComplex q`. Its component in horizontal degree `p` multiplies by `ε(q)^p =
(-1 : ℤˣ)^(q*p)`. -/
noncomputable def signedVerticalHomologyIso (q : ℕ) :
    B.signedVerticalHomologyComplex q ≅ B.verticalHomologyComplex q :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p => ((ComplexShape.down ℕ).ε q) ^ p • Iso.refl _)
    (fun i j hij => by
      change j + 1 = i at hij
      subst i
      change
        (((ComplexShape.down ℕ).ε q) ^ (j + 1) • 𝟙 _) ≫
            (B.verticalHomologyComplex q).d (j + 1) j =
          ((ComplexShape.down ℕ).ε q •
              (B.verticalHomologyComplex q).d (j + 1) j) ≫
            (((ComplexShape.down ℕ).ε q) ^ j • 𝟙 _)
      simp only [Linear.units_smul_comp, Linear.comp_units_smul,
        Category.id_comp, Category.comp_id, smul_smul, pow_succ])

/-- Forward component of the horizontal sign-removal isomorphism.

In horizontal degree `p`, the forward component of `B.signedVerticalHomologyIso q` is `ε(q)^p
• 𝟙 (H_q(B.X p))`. -/
@[simp]
theorem signedVerticalHomologyIso_hom_f (p q : ℕ) :
    (B.signedVerticalHomologyIso q).hom.f p =
      ((ComplexShape.down ℕ).ε q) ^ p •
        𝟙 ((B.X p).homology q) := by
  rfl

/-- Inverse component of the horizontal sign-removal isomorphism.

In horizontal degree `p`, the inverse component of `B.signedVerticalHomologyIso q` is
`(ε(q)^p)⁻¹ • 𝟙 (H_q(B.X p))`. -/
@[simp]
theorem signedVerticalHomologyIso_inv_f (p q : ℕ) :
    (B.signedVerticalHomologyIso q).inv.f p =
      (((ComplexShape.down ℕ).ε q) ^ p)⁻¹ •
        𝟙 ((B.X p).homology q) := by
  rfl

private theorem epsilon_down_succ (p : ℕ) :
    (ComplexShape.down ℕ).ε (p + 1) =
      -(ComplexShape.down ℕ).ε p := by
  have h := ComplexShape.ε_succ
    (c := ComplexShape.down ℕ)
    (show (ComplexShape.down ℕ).Rel (p + 1) p from rfl)
  have h' := congrArg Neg.neg h
  simpa only [neg_neg] using h'.symm

private theorem epsilon_down_succ_pow (p q : ℕ) :
    ((ComplexShape.down ℕ).ε (p + 1)) ^ q =
      (ComplexShape.down ℕ).ε q *
        ((ComplexShape.down ℕ).ε p) ^ q := by
  simp only [ComplexShape.ε_down_ℕ, pow_add, pow_one, mul_pow]
  rw [mul_comm]

/-- Horizontal chain map between signed vertical rows.

The horizontal map from `B.signedRow (p + 1)` to `B.signedRow p` has vertical-degree-`q`
component `ε(q) • (B.d (p + 1) p).f q`. This degree-dependent sign makes the map commute with
the different vertical signs in the two signed rows. -/
noncomputable def partialTotalHorizontalSignedRowMap (p : ℕ) :
    B.signedRow (p + 1) ⟶ B.signedRow p where
  f q := (ComplexShape.down ℕ).ε q • (B.d (p + 1) p).f q
  comm' q q' h := by
    have hp : (ComplexShape.down ℕ).ε (p + 1) =
        -(ComplexShape.down ℕ).ε p := epsilon_down_succ p
    have hq : (ComplexShape.down ℕ).ε q =
        -(ComplexShape.down ℕ).ε q' := by
      have h₀ := ComplexShape.ε_succ (c := ComplexShape.down ℕ) h
      have h₁ := congrArg Neg.neg h₀
      simpa only [neg_neg] using h₁.symm
    change
      ((ComplexShape.down ℕ).ε q • (B.d (p + 1) p).f q) ≫
          ((ComplexShape.down ℕ).ε p • (B.X p).d q q') =
        ((ComplexShape.down ℕ).ε (p + 1) •
            (B.X (p + 1)).d q q') ≫
          ((ComplexShape.down ℕ).ε q' • (B.d (p + 1) p).f q')
    simp only [Linear.units_smul_comp,
      Linear.comp_units_smul, smul_smul]
    rw [(B.d (p + 1) p).comm]
    rw [hp, hq]
    have hscalar :
        (ComplexShape.down ℕ).ε p * (-(ComplexShape.down ℕ).ε q') =
          (ComplexShape.down ℕ).ε q' *
            (-(ComplexShape.down ℕ).ε p) := by
      rw [mul_neg, mul_neg, mul_comm]
    rw [hscalar]

/-- Component of the signed horizontal row map.

For natural `p` and `q`, the degree-`q` component of `B.partialTotalHorizontalSignedRowMap p`
is `ε(q) • (B.d (p + 1) p).f q`. -/
@[simp]
theorem partialTotalHorizontalSignedRowMap_f (p q : ℕ) :
    (B.partialTotalHorizontalSignedRowMap p).f q =
      (ComplexShape.down ℕ).ε q • (B.d (p + 1) p).f q :=
  rfl

/-- Signed horizontal row map agrees with the bicomplex map.

Compose the signed horizontal map with the isomorphism from signed row `p` to `B.X p`. This
equals the signed-row isomorphism at `p + 1` followed by `B.d (p + 1) p`. -/
@[reassoc]
theorem partialTotalHorizontalSignedRowMap_comp_signedRowIso (p : ℕ) :
    B.partialTotalHorizontalSignedRowMap p ≫
        (B.signedRowIso p).hom =
      (B.signedRowIso (p + 1)).hom ≫ B.d (p + 1) p := by
  ext q
  change
    ((ComplexShape.down ℕ).ε q • (B.d (p + 1) p).f q) ≫
        (((ComplexShape.down ℕ).ε p) ^ q • 𝟙 _) =
      (((ComplexShape.down ℕ).ε (p + 1)) ^ q • 𝟙 _) ≫
        (B.d (p + 1) p).f q
  simp only [
    Linear.units_smul_comp, Linear.comp_units_smul,
    Category.id_comp, Category.comp_id, smul_smul]
  have hscalar :
      ((ComplexShape.down ℕ).ε p) ^ q *
          (ComplexShape.down ℕ).ε q =
        ((ComplexShape.down ℕ).ε (p + 1)) ^ q := by
    rw [epsilon_down_succ_pow]
    exact mul_comm _ _
  rw [hscalar]

private theorem partialTotalHorizontalRowShift_homology_coordinate
    (p q : ℕ) :
    let ePlus : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℕ) :=
      ComplexShape.embeddingDown'Add 1 (p + 1)
    let eZero : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℕ) :=
      ComplexShape.embeddingDown'Add 1 p
    let NPlus := p + 1 + q
    let NZero := p + q
    let F := B.partialTotalHorizontalSignedRowMap p
    B.partialTotalHorizontalRowHomology p q ≫
        ((B.signedRow p).extendHomologyIso eZero
          (show eZero.f q = NZero by
            change q + p = p + q
            omega)).hom =
      (ComplexShape.down ℕ).ε q •
        (HomologicalComplex.homologyMap
            (HomologicalComplex.extendMap F ePlus) NPlus ≫
          ((B.signedRow p).extendHomologyIso ePlus
            (show ePlus.f q = NPlus by
              change q + (p + 1) = p + 1 + q
              omega)).hom) := by
  let eNat : (ComplexShape.down ℕ).Embedding (ComplexShape.up ℤ) :=
    ComplexShape.embeddingDownNat
  let ePlus : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℕ) :=
    ComplexShape.embeddingDown'Add 1 (p + 1)
  let eZero : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℕ) :=
    ComplexShape.embeddingDown'Add 1 p
  let NPlus : ℕ := p + 1 + q
  let NZero : ℕ := p + q
  let nPlus : ℤ := -((NPlus : ℕ) : ℤ)
  let nZero : ℤ := -((NZero : ℕ) : ℤ)
  have hNatPlus : eNat.f NPlus = nPlus := rfl
  have hNatZero : eNat.f NZero = nZero := rfl
  have hRowPlus : ePlus.f q = NPlus := by
    change q + (p + 1) = p + 1 + q
    omega
  have hRowZero : eZero.f q = NZero := by
    change q + p = p + q
    omega
  have hN : NZero + 1 = NPlus := by
    dsimp only [NZero, NPlus]
    omega
  have hShift : 1 + nPlus = nZero := by
    dsimp only [nPlus, nZero, NPlus, NZero]
    omega
  have hShiftX : nZero = nPlus + 1 := by
    dsimp only [nPlus, nZero, NPlus, NZero]
    omega
  have hnextPlus : (ComplexShape.up ℤ).next nPlus = nPlus + 1 := by
    exact CochainComplex.next ℤ nPlus
  have hnextZero : (ComplexShape.up ℤ).next nZero = nZero + 1 := by
    exact CochainComplex.next ℤ nZero
  let Kext : CochainComplex C ℤ := (B.totalRow (p + 1)).extend eNat
  let Lext : CochainComplex C ℤ := (B.totalRow p).extend eNat
  let z : Kext ⟶ Lext⟦(1 : ℤ)⟧ := B.partialTotalHorizontalRowShift p
  let F : B.signedRow (p + 1) ⟶ B.signedRow p := B.partialTotalHorizontalSignedRowMap p
  let xRowPlus : (B.totalRow (p + 1)).X NPlus ≅ (B.X (p + 1)).X q :=
    B.totalRowXIso (p + 1) q NPlus (by rfl)
  let xRowZero : (B.totalRow p).X NZero ≅ (B.X p).X q :=
    B.totalRowXIso p q NZero (by rfl)
  let eNatPlus := (B.totalRow (p + 1)).extendHomologyIso
    eNat hNatPlus
  let eNatZero := (B.totalRow p).extendHomologyIso
    eNat hNatZero
  let eRowPlusSource : (B.totalRow (p + 1)).homology NPlus ≅
      (B.signedRow (p + 1)).homology q :=
    (B.signedRow (p + 1)).extendHomologyIso ePlus hRowPlus
  let eRowZero : (B.totalRow p).homology NZero ≅ (B.signedRow p).homology q :=
    (B.signedRow p).extendHomologyIso eZero hRowZero
  let eRowPlusTarget := (B.signedRow p).extendHomologyIso
    ePlus hRowPlus
  let cNatPlus := (B.totalRow (p + 1)).extendCyclesIso
    eNat hNatPlus
  let cNatZero := (B.totalRow p).extendCyclesIso eNat hNatZero
  let cRowPlusSource : (B.totalRow (p + 1)).cycles NPlus ≅
      (B.signedRow (p + 1)).cycles q :=
    (B.signedRow (p + 1)).extendCyclesIso ePlus hRowPlus
  let cRowZero : (B.totalRow p).cycles NZero ≅ (B.signedRow p).cycles q :=
    (B.signedRow p).extendCyclesIso eZero hRowZero
  let δ : Kext.homology nPlus ⟶ Lext.homology nZero :=
    (HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap
      z nPlus nZero (by dsimp [nPlus, nZero, NPlus, NZero]; omega)
  change B.partialTotalHorizontalRowHomology p q ≫ eRowZero.hom =
    (ComplexShape.down ℕ).ε q •
      (HomologicalComplex.homologyMap
          (HomologicalComplex.extendMap F ePlus) NPlus ≫
        eRowPlusTarget.hom)
  have hFextNat :
      HomologicalComplex.homologyMap
          (HomologicalComplex.extendMap F ePlus) NPlus ≫
          eRowPlusTarget.hom =
        eRowPlusSource.hom ≫
          HomologicalComplex.homologyMap F q := by
    exact HomologicalComplex.extendHomologyIso_hom_naturality
      (φ := F) (e := ePlus) (hj' := hRowPlus)
  erw [hFextNat]
  have hHorizontal : B.partialTotalHorizontalRowHomology p q =
      eNatPlus.inv ≫ δ ≫ eNatZero.hom :=
    B.partialTotalHorizontalRowHomology_eq p q
  rw [hHorizontal]
  simp only [Category.assoc]
  change eNatPlus.inv ≫ δ ≫ eNatZero.hom ≫ eRowZero.hom =
    (ComplexShape.down ℕ).ε q •
      (eRowPlusSource.hom ≫ HomologicalComplex.homologyMap F q)
  rw [← cancel_epi eNatPlus.hom]
  simp only [Iso.hom_inv_id_assoc]
  rw [← cancel_epi
    (((B.totalRow (p + 1)).extend eNat).homologyπ nPlus)]
  have hδ : δ = HomologicalComplex.homologyMap z nPlus ≫
      (partialTotalShiftHomologyIso Lext 1 nPlus nZero hShift).hom :=
    partialTotalShiftMapHomology (n := (1 : ℤ)) z nPlus nZero hShift
  rw [hδ]
  slice_lhs 1 2 =>
    rw [HomologicalComplex.homologyπ_naturality]
  let x : Kext.cycles nPlus ⟶ (Lext⟦(1 : ℤ)⟧).X nPlus :=
    Kext.iCycles nPlus ≫ z.f nPlus
  have hx : x ≫ (Lext⟦(1 : ℤ)⟧).d nPlus (nPlus + 1) = 0 := by
    dsimp only [x]
    rw [Category.assoc, z.comm, ← Category.assoc,
      Kext.iCycles_d, zero_comp]
  have hcycles :
      HomologicalComplex.cyclesMap z nPlus =
        (Lext⟦(1 : ℤ)⟧).liftCycles x (nPlus + 1) hnextPlus hx := by
    rw [← cancel_mono ((Lext⟦(1 : ℤ)⟧).iCycles nPlus),
      HomologicalComplex.cyclesMap_i,
      HomologicalComplex.liftCycles_i]
  have hz := B.partialTotalHorizontalRowShift_f_comp_shiftIso p NZero
  have hF := B.partialTotalHorizontalRowF_eq p q
  have hIndex : eNat.f (NZero + 1) = nPlus := by
    rw [hN, hNatPlus]
  have hComponent :
      Kext.iCycles nPlus ≫ z.f nPlus ≫
          (CochainComplex.shiftFunctorObjXIso
            Lext 1 nPlus nZero hShiftX).hom ≫
          ((B.totalRow p).extendXIso eNat hNatZero).hom ≫
          xRowZero.hom =
        (ComplexShape.down ℕ).ε q •
          (Kext.iCycles nPlus ≫
            ((B.totalRow (p + 1)).extendXIso eNat hNatPlus).hom ≫
            xRowPlus.hom ≫
            ((ComplexShape.down ℕ).ε q •
              (B.d (p + 1) p).f q)) := by
    let nrPlus := eNat.f (NZero + 1)
    let nrZero := eNat.f NZero
    have hShiftRow : nrZero = nrPlus + 1 := by
      change -((NZero : ℕ) : ℤ) =
        -(((NZero + 1 : ℕ) : ℤ)) + 1
      omega
    let xRowPlus' := B.totalRowXIso (p + 1) q (NZero + 1) (by
      dsimp only [NZero]
      omega)
    have hComponentRow :
        Kext.iCycles nrPlus ≫ z.f nrPlus ≫
            (CochainComplex.shiftFunctorObjXIso
              Lext 1 nrPlus nrZero hShiftRow).hom ≫
            ((B.totalRow p).extendXIso eNat rfl).hom ≫
            xRowZero.hom =
          (ComplexShape.down ℕ).ε q •
            (Kext.iCycles nrPlus ≫
              ((B.totalRow (p + 1)).extendXIso eNat rfl).hom ≫
              xRowPlus'.hom ≫
              ((ComplexShape.down ℕ).ε q •
                (B.d (p + 1) p).f q)) := by
      slice_lhs 2 3 => rw [hz]
      simp only [Category.assoc]
      slice_lhs 4 5 => rw [Iso.inv_hom_id]
      slice_lhs 3 4 => rw [Category.comp_id]
      rw [hF]
      simp only [Category.assoc]
      slice_lhs 5 6 => rw [Iso.inv_hom_id]
      slice_lhs 4 5 => rw [Category.comp_id]
      let g := Kext.iCycles nrPlus ≫
        ((B.totalRow (p + 1)).extendXIso eNat rfl).hom ≫
        xRowPlus'.hom
      have hg : g ≫ (B.d (p + 1) p).f q =
          (ComplexShape.down ℕ).ε q •
            (g ≫ ((ComplexShape.down ℕ).ε q •
              (B.d (p + 1) p).f q)) := by
        rw [Linear.comp_units_smul, smul_smul,
          Int.units_mul_self, one_smul]
      dsimp only [g, xRowPlus', eNat] at hg ⊢
      simpa only [Category.assoc, Iso.inv_hom_id_assoc] using hg
    let D := {n : ℕ // NZero + 1 = n}
    let dMain : D := ⟨NPlus, hN⟩
    let dRow : D := ⟨NZero + 1, rfl⟩
    let nAt (d : D) : ℤ := eNat.f d.1
    have hShiftAt (d : D) : nZero = nAt d + 1 := by
      change -((NZero : ℕ) : ℤ) = -((d.1 : ℕ) : ℤ) + 1
      have hd := d.2
      omega
    let xRowAt (d : D) := B.totalRowXIso (p + 1) q d.1 (by
      have hd := d.2
      dsimp only [NZero] at hd
      omega)
    let lhsAt (d : D) : Kext.cycles (nAt d) ⟶ (B.X p).X q :=
      Kext.iCycles (nAt d) ≫ z.f (nAt d) ≫
        (CochainComplex.shiftFunctorObjXIso
          Lext 1 (nAt d) nZero (hShiftAt d)).hom ≫
        ((B.totalRow p).extendXIso eNat hNatZero).hom ≫
        xRowZero.hom
    let rhsAt (d : D) : Kext.cycles (nAt d) ⟶ (B.X p).X q :=
      (ComplexShape.down ℕ).ε q •
        (Kext.iCycles (nAt d) ≫
          ((B.totalRow (p + 1)).extendXIso eNat rfl).hom ≫
          (xRowAt d).hom ≫
          ((ComplexShape.down ℕ).ε q •
            (B.d (p + 1) p).f q))
    have hRow : lhsAt dRow = rhsAt dRow := by
      change
        Kext.iCycles nrPlus ≫ z.f nrPlus ≫
            (CochainComplex.shiftFunctorObjXIso
              Lext 1 nrPlus nrZero hShiftRow).hom ≫
            ((B.totalRow p).extendXIso eNat rfl).hom ≫
            xRowZero.hom =
          (ComplexShape.down ℕ).ε q •
            (Kext.iCycles nrPlus ≫
              ((B.totalRow (p + 1)).extendXIso eNat rfl).hom ≫
              xRowPlus'.hom ≫
              ((ComplexShape.down ℕ).ε q •
                (B.d (p + 1) p).f q))
      exact hComponentRow
    have hd : dMain = dRow := by
      apply Subtype.ext
      exact hN.symm
    change lhsAt dMain = rhsAt dMain
    exact partialTotalTransportHomEquality lhsAt rhsAt hd hRow
  have hRowZeroICycles :
      cRowZero.hom ≫ (B.signedRow p).iCycles q =
        (B.totalRow p).iCycles NZero ≫
          xRowZero.hom := by
    have h := HomologicalComplex.extendCyclesIso_hom_iCycles
      (K := B.signedRow p) (e := eZero) (hj' := hRowZero)
    change cRowZero.hom ≫ (B.signedRow p).iCycles q =
      (B.totalRow p).iCycles NZero ≫ xRowZero.hom at h
    exact h
  have hRowPlusICycles :
      cRowPlusSource.hom ≫ (B.signedRow (p + 1)).iCycles q =
        (B.totalRow (p + 1)).iCycles NPlus ≫
          xRowPlus.hom := by
    have h := HomologicalComplex.extendCyclesIso_hom_iCycles
      (K := B.signedRow (p + 1)) (e := ePlus) (hj' := hRowPlus)
    change cRowPlusSource.hom ≫ (B.signedRow (p + 1)).iCycles q =
      (B.totalRow (p + 1)).iCycles NPlus ≫ xRowPlus.hom at h
    exact h
  have hRowZeroHomologyπ :
      (B.totalRow p).homologyπ NZero ≫ eRowZero.hom =
        cRowZero.hom ≫ (B.signedRow p).homologyπ q := by
    simpa only [totalRow] using
      (HomologicalComplex.homologyπ_extendHomologyIso_hom
        (K := B.signedRow p) (e := eZero) (hj' := hRowZero))
  have hRowPlusHomologyπ :
      (B.totalRow (p + 1)).homologyπ NPlus ≫
          eRowPlusSource.hom =
        cRowPlusSource.hom ≫
          (B.signedRow (p + 1)).homologyπ q := by
    simpa only [totalRow] using
      (HomologicalComplex.homologyπ_extendHomologyIso_hom
        (K := B.signedRow (p + 1)) (e := ePlus) (hj' := hRowPlus))
  have hLeftCycles
      (hy :
        (x ≫ (CochainComplex.shiftFunctorObjXIso
          Lext 1 nPlus nZero hShiftX).hom) ≫
            Lext.d nZero (nZero + 1) = 0) :
      Lext.liftCycles
          (x ≫ (CochainComplex.shiftFunctorObjXIso
            Lext 1 nPlus nZero hShiftX).hom)
          (nZero + 1) hnextZero hy ≫
          cNatZero.hom ≫ cRowZero.hom ≫
          (B.signedRow p).iCycles q =
        x ≫
          (CochainComplex.shiftFunctorObjXIso
            Lext 1 nPlus nZero hShiftX).hom ≫
          ((B.totalRow p).extendXIso eNat hNatZero).hom ≫
          xRowZero.hom := by
    dsimp only [signedRow]
    have hNatZeroICycles :
        cNatZero.hom ≫ (B.totalRow p).iCycles NZero =
          Lext.iCycles nZero ≫ ((B.totalRow p).extendXIso eNat hNatZero).hom :=
      HomologicalComplex.extendCyclesIso_hom_iCycles
        (K := B.totalRow p) (e := eNat) (hj' := hNatZero)
    have hLift :
        Lext.liftCycles
            (x ≫ (CochainComplex.shiftFunctorObjXIso Lext 1 nPlus nZero hShiftX).hom)
            (nZero + 1) hnextZero hy ≫ Lext.iCycles nZero =
          x ≫ (CochainComplex.shiftFunctorObjXIso Lext 1 nPlus nZero hShiftX).hom := by
      rw [HomologicalComplex.liftCycles_i]
    calc
      _ = Lext.liftCycles
          (x ≫ (CochainComplex.shiftFunctorObjXIso Lext 1 nPlus nZero hShiftX).hom)
          (nZero + 1) hnextZero hy ≫
            cNatZero.hom ≫ (B.totalRow p).iCycles NZero ≫ xRowZero.hom := by
        simpa only [Category.assoc, signedRow] using
          congrArg (fun f => Lext.liftCycles
            (x ≫ (CochainComplex.shiftFunctorObjXIso Lext 1 nPlus nZero hShiftX).hom)
            (nZero + 1) hnextZero hy ≫ cNatZero.hom ≫ f) hRowZeroICycles
      _ = Lext.liftCycles
          (x ≫ (CochainComplex.shiftFunctorObjXIso Lext 1 nPlus nZero hShiftX).hom)
          (nZero + 1) hnextZero hy ≫ Lext.iCycles nZero ≫
            ((B.totalRow p).extendXIso eNat hNatZero).hom ≫ xRowZero.hom := by
        simpa only [Category.assoc] using
          congrArg (fun f => Lext.liftCycles
            (x ≫ (CochainComplex.shiftFunctorObjXIso Lext 1 nPlus nZero hShiftX).hom)
            (nZero + 1) hnextZero hy ≫ f ≫ xRowZero.hom) hNatZeroICycles
      _ = _ := by
        simpa only [Category.assoc] using
          congrArg (fun f => f ≫ ((B.totalRow p).extendXIso eNat hNatZero).hom ≫
            xRowZero.hom) hLift
  have hRightCycles :
      cNatPlus.hom ≫ cRowPlusSource.hom ≫
          HomologicalComplex.cyclesMap F q ≫
          (B.signedRow p).iCycles q =
        Kext.iCycles nPlus ≫
          ((B.totalRow (p + 1)).extendXIso eNat hNatPlus).hom ≫
          xRowPlus.hom ≫
          ((ComplexShape.down ℕ).ε q •
            (B.d (p + 1) p).f q) := by
    dsimp only [signedRow]
    have hNatPlusICycles :
        cNatPlus.hom ≫ (B.totalRow (p + 1)).iCycles NPlus =
          Kext.iCycles nPlus ≫
            ((B.totalRow (p + 1)).extendXIso eNat hNatPlus).hom :=
      HomologicalComplex.extendCyclesIso_hom_iCycles
        (K := B.totalRow (p + 1)) (e := eNat) (hj' := hNatPlus)
    have hFICycles :
        HomologicalComplex.cyclesMap F q ≫ (B.signedRow p).iCycles q =
          (B.signedRow (p + 1)).iCycles q ≫
            ((ComplexShape.down ℕ).ε q • (B.d (p + 1) p).f q) := by
      have hf : F.f q = (ComplexShape.down ℕ).ε q • (B.d (p + 1) p).f q :=
        B.partialTotalHorizontalSignedRowMap_f p q
      exact (HomologicalComplex.cyclesMap_i F q).trans
        (congrArg (fun t => (B.signedRow (p + 1)).iCycles q ≫ t) hf)
    calc
      _ = cNatPlus.hom ≫ cRowPlusSource.hom ≫
          (B.signedRow (p + 1)).iCycles q ≫
            ((ComplexShape.down ℕ).ε q • (B.d (p + 1) p).f q) := by
        simpa only [Category.assoc, signedRow] using
          congrArg (fun f => cNatPlus.hom ≫ cRowPlusSource.hom ≫ f) hFICycles
      _ = cNatPlus.hom ≫ (B.totalRow (p + 1)).iCycles NPlus ≫
          xRowPlus.hom ≫ ((ComplexShape.down ℕ).ε q • (B.d (p + 1) p).f q) := by
        simpa only [Category.assoc, signedRow] using
          congrArg (fun f => cNatPlus.hom ≫ f ≫
            ((ComplexShape.down ℕ).ε q • (B.d (p + 1) p).f q)) hRowPlusICycles
      _ = Kext.iCycles nPlus ≫
          ((B.totalRow (p + 1)).extendXIso eNat hNatPlus).hom ≫
            xRowPlus.hom ≫ ((ComplexShape.down ℕ).ε q • (B.d (p + 1) p).f q) := by
        simpa only [Category.assoc] using
          congrArg (fun f => f ≫ xRowPlus.hom ≫
            ((ComplexShape.down ℕ).ε q • (B.d (p + 1) p).f q)) hNatPlusICycles
  have hCycle
      (hy :
        (x ≫ (CochainComplex.shiftFunctorObjXIso
          Lext 1 nPlus nZero hShiftX).hom) ≫
            Lext.d nZero (nZero + 1) = 0) :
      Lext.liftCycles
          (x ≫ (CochainComplex.shiftFunctorObjXIso
            Lext 1 nPlus nZero hShiftX).hom)
          (nZero + 1) hnextZero hy ≫
          cNatZero.hom ≫ cRowZero.hom =
        (ComplexShape.down ℕ).ε q •
          (cNatPlus.hom ≫ cRowPlusSource.hom ≫
            HomologicalComplex.cyclesMap F q) := by
    let a := Lext.liftCycles
      (x ≫ (CochainComplex.shiftFunctorObjXIso Lext 1 nPlus nZero hShiftX).hom)
      (nZero + 1) hnextZero hy ≫ cNatZero.hom ≫ cRowZero.hom
    let b := cNatPlus.hom ≫ cRowPlusSource.hom
    let k := HomologicalComplex.cyclesMap F q
    let i : (B.signedRow p).cycles q ⟶ (B.X p).X q :=
      (B.signedRow p).iCycles q ≫ eqToHom (HomologicalComplex₂.signedRow_X B p q)
    let : Mono i := by dsimp only [i]; infer_instance
    have hout := partialTotalCycleCoordinateComm (D := C)
      ((ComplexShape.down ℕ).ε q) hComponent a b k i
      (by
        dsimp only [a, i]
        rw [partialTotalSignedRowXHom]
        have hpost := congrArg
          (fun z => z ≫ eqToHom (HomologicalComplex₂.signedRow_X B p q))
          (hLeftCycles hy)
        rw [partialTotalSignedRowXHom] at hpost
        have hnormalized := hpost.trans (Category.comp_id _)
        simpa only [Category.assoc, Category.comp_id, x] using hnormalized)
      (by
        dsimp only [b, k, i]
        rw [partialTotalSignedRowXHom]
        have hpost := congrArg
          (fun z => z ≫ eqToHom (HomologicalComplex₂.signedRow_X B p q)) hRightCycles
        rw [partialTotalSignedRowXHom] at hpost
        have hnormalized := hpost.trans (Category.comp_id _)
        simpa only [Category.assoc, Category.comp_id] using hnormalized)
    simpa only [a, b, k, Category.assoc] using hout
  have hRightHomology :
      Kext.homologyπ nPlus ≫ eNatPlus.hom ≫
          eRowPlusSource.hom ≫
          HomologicalComplex.homologyMap F q =
        cNatPlus.hom ≫ cRowPlusSource.hom ≫
          HomologicalComplex.cyclesMap F q ≫
          (B.signedRow p).homologyπ q := by
    slice_lhs 1 2 =>
      rw [HomologicalComplex.homologyπ_extendHomologyIso_hom]
    simp only [Category.assoc]
    slice_lhs 2 3 => rw [hRowPlusHomologyπ]
    simp only [Category.assoc]
    slice_lhs 3 4 =>
      rw [HomologicalComplex.homologyπ_naturality]
  rw [hcycles]
  obtain ⟨hy, hShiftCycles⟩ :=
    partialTotalLiftCyclesShiftHomology (n := (1 : ℤ)) (i := nPlus)
      Lext x (nPlus + 1) hnextPlus hx nZero hShift (nZero + 1) hnextZero
  have hShiftTail :
      (Lext⟦(1 : ℤ)⟧).liftCycles x (nPlus + 1) hnextPlus hx ≫
          (Lext⟦(1 : ℤ)⟧).homologyπ nPlus ≫
          (partialTotalShiftHomologyIso Lext 1 nPlus nZero hShift).hom ≫
          eNatZero.hom ≫ eRowZero.hom =
        Lext.liftCycles
            (x ≫ (CochainComplex.shiftFunctorObjXIso Lext 1 nPlus nZero hShiftX).hom)
            (nZero + 1) hnextZero hy ≫
          Lext.homologyπ nZero ≫ eNatZero.hom ≫ eRowZero.hom := by
    simpa only [Category.assoc] using
      congrArg (fun t : Kext.cycles nPlus ⟶ Lext.homology nZero =>
        t ≫ eNatZero.hom ≫ eRowZero.hom) hShiftCycles
  simp only [Category.assoc]
  rw [hShiftTail]
  slice_lhs 2 3 =>
    rw [HomologicalComplex.homologyπ_extendHomologyIso_hom]
  simp only [Category.assoc]
  rw [hRowZeroHomologyπ]
  simp only [Linear.comp_units_smul]
  rw [hRightHomology]
  slice_lhs 1 3 => rw [hCycle]
  simp only [ComplexShape.ε_down_ℕ, Linear.units_smul_comp,
    Category.assoc]

/-- Horizontal row homology yields the signed vertical-homology differential.

Transport the horizontal row homology map from total degrees `p + 1 + q` and `p + q` to
vertical homology through `B.totalRowHomologyIso`. The resulting map is the differential from
`p + 1` to `p` in `B.signedVerticalHomologyComplex q`, including its factor `ε(q)`. -/
@[reassoc]
theorem partialTotalHorizontalRowHomology_totalRowHomologyIso
    (p q : ℕ) :
    B.partialTotalHorizontalRowHomology p q ≫
        (B.totalRowHomologyIso p q).hom =
      (B.totalRowHomologyIso (p + 1) q).hom ≫
        (B.signedVerticalHomologyComplex q).d (p + 1) p := by
  let ePlus : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℕ) :=
    ComplexShape.embeddingDown'Add 1 (p + 1)
  let eZero : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℕ) :=
    ComplexShape.embeddingDown'Add 1 p
  let NPlus : ℕ := p + 1 + q
  let NZero : ℕ := p + q
  let F : B.signedRow (p + 1) ⟶ B.signedRow p := B.partialTotalHorizontalSignedRowMap p
  have hRowPlus : ePlus.f q = NPlus := by
    change q + (p + 1) = p + 1 + q
    omega
  have hRowZero : eZero.f q = NZero := by
    change q + p = p + q
    omega
  let eRowPlusSource : (B.totalRow (p + 1)).homology NPlus ≅
      (B.signedRow (p + 1)).homology q :=
    (B.signedRow (p + 1)).extendHomologyIso ePlus hRowPlus
  let eRowPlusTarget :=
    (B.signedRow p).extendHomologyIso ePlus hRowPlus
  let eRowZero : (B.totalRow p).homology NZero ≅ (B.signedRow p).homology q :=
    (B.signedRow p).extendHomologyIso eZero hRowZero
  have hCoordinate :=
    B.partialTotalHorizontalRowShift_homology_coordinate p q
  have hFextNat :
      HomologicalComplex.homologyMap
          (HomologicalComplex.extendMap F ePlus) NPlus ≫
          eRowPlusTarget.hom =
        eRowPlusSource.hom ≫
          HomologicalComplex.homologyMap F q := by
    exact HomologicalComplex.extendHomologyIso_hom_naturality
      (φ := F) (e := ePlus) (hj' := hRowPlus)
  have hMiddle :
      B.partialTotalHorizontalRowHomology p q ≫ eRowZero.hom =
        (ComplexShape.down ℕ).ε q •
          (eRowPlusSource.hom ≫
            HomologicalComplex.homologyMap F q) :=
    hCoordinate.trans
      (congrArg (fun f => (ComplexShape.down ℕ).ε q • f) hFextNat)
  have hSignedHomology :
      HomologicalComplex.homologyMap F q ≫
          (HomologicalComplex.homologyMapIso (B.signedRowIso p) q).hom =
        (HomologicalComplex.homologyMapIso
            (B.signedRowIso (p + 1)) q).hom ≫
          HomologicalComplex.homologyMap (B.d (p + 1) p) q := by
    have h := congrArg
      (fun f => HomologicalComplex.homologyMap f q)
      (B.partialTotalHorizontalSignedRowMap_comp_signedRowIso p)
    simpa only [HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMapIso_hom] using h
  have hTotalZero :
      (B.totalRowHomologyIso p q).hom =
        eRowZero.hom ≫
          (HomologicalComplex.homologyMapIso (B.signedRowIso p) q).hom := by
    rfl
  have hTotalPlus :
      (B.totalRowHomologyIso (p + 1) q).hom =
        eRowPlusSource.hom ≫
          (HomologicalComplex.homologyMapIso
            (B.signedRowIso (p + 1)) q).hom := by
    rfl
  let h : (B.totalRow (p + 1)).homology NPlus ⟶ (B.totalRow p).homology NZero :=
    B.partialTotalHorizontalRowHomology p q
  let r₀ : (B.signedRow (p + 1)).homology q ⟶ (B.X (p + 1)).homology q :=
    (HomologicalComplex.homologyMapIso (B.signedRowIso (p + 1)) q).hom
  let r₁ : (B.signedRow p).homology q ⟶ (B.X p).homology q :=
    (HomologicalComplex.homologyMapIso (B.signedRowIso p) q).hom
  let f : (B.signedRow (p + 1)).homology q ⟶ (B.signedRow p).homology q :=
    HomologicalComplex.homologyMap F q
  let g : (B.X (p + 1)).homology q ⟶ (B.X p).homology q :=
    HomologicalComplex.homologyMap (B.d (p + 1) p) q
  let dSigned : (B.X (p + 1)).homology q ⟶ (B.X p).homology q :=
    (B.signedVerticalHomologyComplex q).d (p + 1) p
  let e₀ : (B.totalRow (p + 1)).homology NPlus ≅ (B.X (p + 1)).homology q :=
    B.totalRowHomologyIso (p + 1) q
  let e₁ : (B.totalRow p).homology NZero ≅ (B.X p).homology q :=
    B.totalRowHomologyIso p q
  have h₀ : e₀.hom = eRowPlusSource.hom ≫ r₀ := hTotalPlus
  have h₁ : e₁.hom = eRowZero.hom ≫ r₁ := hTotalZero
  have hd : dSigned = (ComplexShape.down ℕ).ε q • g :=
    B.signedVerticalHomologyComplex_d (p + 1) p q
  have hsquare : h ≫ (eRowZero.hom ≫ r₁) =
      (eRowPlusSource.hom ≫ r₀) ≫ ((ComplexShape.down ℕ).ε q • g) :=
    partialTotalSignedCoordinateSquare ((ComplexShape.down ℕ).ε q)
      h eRowPlusSource eRowZero r₀ r₁ f g hMiddle hSignedHomology
  change h ≫ e₁.hom = e₀.hom ≫ dSigned
  calc
    h ≫ e₁.hom = h ≫ (eRowZero.hom ≫ r₁) := congrArg (fun k => h ≫ k) h₁
    _ = (eRowPlusSource.hom ≫ r₀) ≫ ((ComplexShape.down ℕ).ε q • g) := hsquare
    _ = e₀.hom ≫ dSigned :=
      congrArg₂ (fun a b => a ≫ b) h₀.symm hd.symm

private theorem partialTotalHorizontalRowHomology_totalRowHomologyIsoAtAux
    (p q nPlus nZero : ℕ)
    (hPlus : (p + 1) + q = nPlus)
    (hZero : p + q = nZero)
    (hShift :
      1 + ComplexShape.embeddingDownNat.f nPlus =
        ComplexShape.embeddingDownNat.f nZero) :
    let eNat := ComplexShape.embeddingDownNat
    let nPlus' : ℤ := eNat.f nPlus
    let nZero' : ℤ := eNat.f nZero
    let rAt :
        (B.totalRow (p + 1)).homology nPlus ⟶
          (B.totalRow p).homology nZero :=
      ((B.totalRow (p + 1)).extendHomologyIso eNat rfl).inv ≫
        (HomologicalComplex.homologyFunctor C
          (ComplexShape.up ℤ) 0).shiftMap
            (B.partialTotalHorizontalRowShift p) nPlus' nZero' hShift ≫
        ((B.totalRow p).extendHomologyIso eNat rfl).hom
    rAt ≫
        (B.totalRowHomologyIsoAt p q nZero hZero).hom =
      (B.totalRowHomologyIsoAt
          (p + 1) q nPlus hPlus).hom ≫
        (B.signedVerticalHomologyComplex q).d (p + 1) p := by
  subst nPlus
  subst nZero
  have hIsoPlus :
      B.totalRowHomologyIsoAt
          (p + 1) q ((p + 1) + q) rfl =
        B.totalRowHomologyIso (p + 1) q := by
    rfl
  have hIsoZero :
      B.totalRowHomologyIsoAt p q (p + q) rfl =
        B.totalRowHomologyIso p q := by
    rfl
  rw [hIsoPlus, hIsoZero]
  change B.partialTotalHorizontalRowHomology p q ≫
      (B.totalRowHomologyIso p q).hom =
    (B.totalRowHomologyIso (p + 1) q).hom ≫
      (B.signedVerticalHomologyComplex q).d (p + 1) p
  exact B.partialTotalHorizontalRowHomology_totalRowHomologyIso p q

namespace PartialTotalSecondPageInternal

/-- Horizontal row homology commutes with the total-row coordinates at the specified degrees. -/
theorem partialTotalHorizontalRowHomology_totalRowHomologyIsoAt
    (p q : ℕ)
    (hPlus : (p + 1) + q = (q + p) + 1)
    (hZero : p + q = q + p) :
    let eNat := ComplexShape.embeddingDownNat
    let NZero := q + p
    let NPlus := NZero + 1
    let nPlus : ℤ := eNat.f NPlus
    let nZero : ℤ := eNat.f NZero
    let rAt :
        (B.totalRow (p + 1)).homology NPlus ⟶
          (B.totalRow p).homology NZero :=
      ((B.totalRow (p + 1)).extendHomologyIso eNat rfl).inv ≫
        (HomologicalComplex.homologyFunctor C
          (ComplexShape.up ℤ) 0).shiftMap
            (B.partialTotalHorizontalRowShift p) nPlus nZero (by
              change 1 + -((NPlus : ℕ) : ℤ) = -((NZero : ℕ) : ℤ)
              omega) ≫
        ((B.totalRow p).extendHomologyIso eNat rfl).hom
    rAt ≫
        (B.totalRowHomologyIsoAt p q NZero hZero).hom =
      (B.totalRowHomologyIsoAt
          (p + 1) q NPlus hPlus).hom ≫
        (B.signedVerticalHomologyComplex q).d (p + 1) p := by
  have hShift :
      1 + ComplexShape.embeddingDownNat.f (q + p + 1) =
        ComplexShape.embeddingDownNat.f (q + p) := by
    change 1 + -((q + p + 1 : ℕ) : ℤ) = -((q + p : ℕ) : ℤ)
    omega
  exact B.partialTotalHorizontalRowHomology_totalRowHomologyIsoAtAux
    p q (q + p + 1) (q + p) hPlus hZero hShift


end PartialTotalSecondPageInternal

/-- Homology of a fixed first-page row in bidegree coordinates.

Restrict the first page along `p ↦ (p, q)`. Its homology in horizontal degree `p` is
isomorphic to the homology of the full first-page complex at `(p, q)`. -/
noncomputable def partialTotalFirstPageRowRestrictionHomologyIso (p q : ℕ) :
    ((((B.partialTotalSpectralObject.spectralSequence core).page 1).restriction
        (partialTotalFirstPageRowEmbedding q)).homology p) ≅
      ((B.partialTotalSpectralObject.spectralSequence core).page 1).homology
        (p, q) := by
  let P₁ := (B.partialTotalSpectralObject.spectralSequence core).page 1
  let e := partialTotalFirstPageRowEmbedding q
  refine P₁.restrictionHomologyIsoAt e p ?_ ?_
  · apply (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩).prev_eq'
    exact e.rel (by
      change p + 1 = (ComplexShape.down ℕ).prev p
      simp)
  · rcases p with _ | p
    · simp only [ChainComplex.next_nat_zero]
      apply (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩).next_eq_self'
      intro z hz
      have hfst : (0 : ℤ) + (-1 : ℤ) = z.1 :=
        ((ComplexShape.spectralSequenceNat_rel_iff
          ⟨(-1 : ℤ), 0⟩ (0, q) z).mp hz).1
      omega
    · exact (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩).next_eq'
        (e.rel (by
          simp only [ChainComplex.next_nat_succ]
          rfl))

private theorem partialTotalIsoCoordinatesComm
    {D : Type*} [Category D] {A₀ A₁ B₀ B₁ C₀ C₁ : D}
    (e₀ : A₀ ≅ B₀) (e₁ : A₁ ≅ B₁) (r₀ : B₀ ≅ C₀) (r₁ : B₁ ≅ C₁)
    (f : B₀ ⟶ B₁) (g : C₀ ⟶ C₁) (d : A₀ ⟶ A₁)
    (hrow : f ≫ r₁.hom = r₀.hom ≫ g)
    (hpage : d = e₀.hom ≫ f ≫ e₁.inv) :
    (e₀.hom ≫ r₀.hom) ≫ g = d ≫ (e₁.hom ≫ r₁.hom) :=
  (partialTotalIsoCoordinateComm e₀ e₁ r₀ r₁ f g hrow).trans
    (congrArg (fun t : A₀ ⟶ A₁ => t ≫ (e₁.hom ≫ r₁.hom)) hpage.symm)

private theorem partialTotalFirstPageRestrictionD
    (P : HomologicalComplex C (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩))
    (q p : ℕ) :
    (P.restriction (partialTotalFirstPageRowEmbedding q)).d (p + 1) p =
      P.d (p + 1, q) (p, q) := by
  let e := partialTotalFirstPageRowEmbedding q
  rw [P.restriction_d_eq e
    (show e.f (p + 1) = (p + 1, q) by rfl)
    (show e.f p = (p, q) by rfl)]
  change (𝟙 (P.X (p + 1, q))) ≫ P.d (p + 1, q) (p, q) ≫
    𝟙 (P.X (p, q)) = P.d (p + 1, q) (p, q)
  simp only [Category.id_comp, Category.comp_id]

private theorem partialTotalFirstPageCoordinateComm
    {D : Type*} [Category D] [Abelian D]
    (P : HomologicalComplex D (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩))
    (L : ChainComplex D ℕ) (q : ℕ) (Y : ℕ → D)
    (e : ∀ p, P.X (p, q) ≅ Y p) (r : ∀ p, Y p ≅ L.X p)
    (f : ∀ p, Y (p + 1) ⟶ Y p)
    (hpage : ∀ p, P.d (p + 1, q) (p, q) = (e (p + 1)).hom ≫ f p ≫ (e p).inv)
    (hrow : ∀ p, f p ≫ (r p).hom = (r (p + 1)).hom ≫ L.d (p + 1) p) :
    ∀ i j (_hij : (ComplexShape.down ℕ).Rel i j),
      (e i ≪≫ r i).hom ≫ L.d i j =
        (P.restriction (partialTotalFirstPageRowEmbedding q)).d i j ≫ (e j ≪≫ r j).hom := by
  intro i j hij
  change j + 1 = i at hij
  subst i
  have hd :
      (P.restriction (partialTotalFirstPageRowEmbedding q)).d (j + 1) j =
        (e (j + 1)).hom ≫ f j ≫ (e j).inv :=
    (partialTotalFirstPageRestrictionD (C := D) P q j).trans (hpage j)
  change ((e (j + 1)).hom ≫ (r (j + 1)).hom) ≫ L.d (j + 1) j =
    _ ≫ ((e j).hom ≫ (r j).hom)
  exact partialTotalIsoCoordinatesComm
    (e (j + 1)) (e j) (r (j + 1)) (r j) (f j) (L.d (j + 1) j)
    ((P.restriction (partialTotalFirstPageRowEmbedding q)).d (j + 1) j)
    (hrow j) hd

/-- First-page row as signed vertical homology.

At fixed vertical degree `q`, the first-page complex restricted to `p ↦ (p, q)` is isomorphic
to `B.signedVerticalHomologyComplex q`. The component at `p` is the first-page total-row
homology coordinate followed by the signed-row comparison with `H_q(B.X p)`. -/
noncomputable def partialTotalFirstPageSignedVerticalHomologyIso (q : ℕ) :
    @CategoryTheory.Iso (ChainComplex C ℕ) inferInstance
      (((B.partialTotalSpectralObject.spectralSequence core).page 1).restriction
        (partialTotalFirstPageRowEmbedding q))
      (B.signedVerticalHomologyComplex q) := by
  let P₁ : HomologicalComplex C
      (ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩) :=
    (B.partialTotalSpectralObject.spectralSequence core).page 1
  let L : ChainComplex C ℕ := B.signedVerticalHomologyComplex q
  let Y : ℕ → C := fun p => (B.totalRow p).homology (p + q)
  let e : ∀ p, P₁.X (p, q) ≅ Y p :=
    fun p => B.partialTotalSpectralSequenceFirstPageRowIso p q
  have hLX : ∀ p, L.X p = (B.X p).homology q :=
    fun p => B.signedVerticalHomologyComplex_X p q
  let r : ∀ p, Y p ≅ L.X p := fun p =>
    Eq.mpr (congrArg (fun Z : C => Y p ≅ Z) (hLX p)) (B.totalRowHomologyIso p q)
  let f : ∀ p, Y (p + 1) ⟶ Y p := fun p => B.partialTotalHorizontalRowHomology p q
  have hpage : ∀ p, P₁.d (p + 1, q) (p, q) = (e (p + 1)).hom ≫ f p ≫ (e p).inv :=
    fun p => B.partialTotalSpectralSequenceFirstPage_d_eq p q
  have hrow : ∀ p, f p ≫ (r p).hom = (r (p + 1)).hom ≫ L.d (p + 1) p :=
    fun p => B.partialTotalHorizontalRowHomology_totalRowHomologyIso p q
  have hcomm : ∀ i j (_hij : (ComplexShape.down ℕ).Rel i j),
      (e i ≪≫ r i).hom ≫ L.d i j =
        (P₁.restriction (partialTotalFirstPageRowEmbedding q)).d i j ≫ (e j ≪≫ r j).hom := by
    exact partialTotalFirstPageCoordinateComm P₁ L q Y e r f hpage hrow
  exact HomologicalComplex.Hom.isoOfComponents
    (C₁ := P₁.restriction (partialTotalFirstPageRowEmbedding q)) (C₂ := L)
    (fun p => e p ≪≫ r p) hcomm

/-- Forward component of the signed first-page row comparison.

The degree-`p` forward component of the signed first-page row isomorphism is
`(B.partialTotalSpectralSequenceFirstPageRowIso p q).hom` followed by `(B.totalRowHomologyIso
p q).hom`. -/
@[simp]
theorem partialTotalFirstPageSignedVerticalHomologyIso_hom_f (p q : ℕ) :
    (B.partialTotalFirstPageSignedVerticalHomologyIso q).hom.f p =
      (B.partialTotalSpectralSequenceFirstPageRowIso p q).hom ≫
        (B.totalRowHomologyIso p q).hom := by
  rfl

/-- Inverse component of the signed first-page row comparison.

The degree-`p` inverse component of the signed first-page row isomorphism is
`(B.totalRowHomologyIso p q).inv` followed by `(B.partialTotalSpectralSequenceFirstPageRowIso
p q).inv`. -/
@[simp]
theorem partialTotalFirstPageSignedVerticalHomologyIso_inv_f (p q : ℕ) :
    (B.partialTotalFirstPageSignedVerticalHomologyIso q).inv.f p =
      (B.totalRowHomologyIso p q).inv ≫
        (B.partialTotalSpectralSequenceFirstPageRowIso p q).inv := by
  rfl

/-- At bidegree `(p, q)`, the first page of the partial-total spectral sequence is isomorphic
to the degree-`p` object of the signed vertical-homology complex. This isomorphism evaluates
the canonical signed first-page row comparison. -/
@[irreducible]
noncomputable def partialTotalFirstPageSignedVerticalHomologyComponentIso (p q : ℕ) :
    ((B.partialTotalSpectralObject.spectralSequence core).page 1).X (p, q) ≅
      (B.signedVerticalHomologyComplex q).X p :=
  (HomologicalComplex.eval C (ComplexShape.down ℕ) p).mapIso
    (B.partialTotalFirstPageSignedVerticalHomologyIso q)

/-- First-page row as ordinary vertical homology.

At fixed vertical degree `q`, identify the restricted first page with signed vertical homology
and then remove the horizontal sign by `ε(q)^p` in degree `p`. The resulting complex
isomorphism has target `B.verticalHomologyComplex q`. -/
noncomputable def partialTotalFirstPageVerticalHomologyIso (q : ℕ) :
    ((B.partialTotalSpectralObject.spectralSequence core).page 1).restriction
        (partialTotalFirstPageRowEmbedding q) ≅
      B.verticalHomologyComplex q :=
  B.partialTotalFirstPageSignedVerticalHomologyIso q ≪≫
    B.signedVerticalHomologyIso q

/-- Spectral interval coordinate for the second page.

For natural `p` and `q`, let the integer filtration cuts be `p - 2 ≤ p - 1 ≤ p ≤ p + 1`,
interpreted in `EInt`. With consecutive cochain degrees `-p-q-1`, `-p-q`, and `-p-q+1`, the
spectral object's `E` construction on these three arrows is the second-page coordinate. -/
noncomputable def partialTotalSpectralSequencePageTwoCoordinate
    (p q : ℕ) : C := by
  let Y := B.partialTotalSpectralObject
  let i₀ : EInt := (((p : ℤ) - 2 : ℤ) : EInt)
  let i₁ : EInt := (((p : ℤ) - 1 : ℤ) : EInt)
  let i₂ : EInt := ((p : ℤ) : EInt)
  let i₃ : EInt := (((p : ℤ) + 1 : ℤ) : EInt)
  let n₀ : ℤ := -(p : ℤ) - (q : ℤ) - 1
  let n₁ : ℤ := -(p : ℤ) - (q : ℤ)
  let n₂ : ℤ := -(p : ℤ) - (q : ℤ) + 1
  have hi₀₁ : i₀ ≤ i₁ := by
    dsimp only [i₀, i₁]
    simp only [WithBotTop.coe_le_coe]
    omega
  have hi₁₂ : i₁ ≤ i₂ := by
    dsimp only [i₁, i₂]
    simp only [WithBotTop.coe_le_coe]
    omega
  have hi₂₃ : i₂ ≤ i₃ := by
    dsimp only [i₂, i₃]
    simp only [WithBotTop.coe_le_coe]
    omega
  have hn₁ : n₀ + 1 = n₁ := by omega
  have hn₂ : n₁ + 1 = n₂ := by omega
  exact Y.E (homOfLE hi₀₁) (homOfLE hi₁₂) (homOfLE hi₂₃)
    n₀ n₁ n₂ hn₁ hn₂

/-- Second-page object as its four-cut spectral coordinate.

The second-page object at `(p, q)` is isomorphic to
`B.partialTotalSpectralSequencePageTwoCoordinate p q`, using cuts `p - 2`, `p - 1`, `p`, and
`p + 1` and middle cochain degree `-p - q`. -/
noncomputable def partialTotalSpectralSequencePageTwoIso (p q : ℕ) :
    ((B.partialTotalSpectralObject.spectralSequence core).page (2 : ℤ)).X
        (p, q) ≅
      B.partialTotalSpectralSequencePageTwoCoordinate p q := by
  let Y := B.partialTotalSpectralObject
  let r : ℤ := 2
  let pq : ℕ × ℕ := (p, q)
  let i₀ : EInt := (((p : ℤ) - 2 : ℤ) : EInt)
  let i₁ : EInt := (((p : ℤ) - 1 : ℤ) : EInt)
  let i₂ : EInt := ((p : ℤ) : EInt)
  let i₃ : EInt := (((p : ℤ) + 1 : ℤ) : EInt)
  let n₀ : ℤ := -(p : ℤ) - (q : ℤ) - 1
  let n₁ : ℤ := -(p : ℤ) - (q : ℤ)
  let n₂ : ℤ := -(p : ℤ) - (q : ℤ) + 1
  have hr : (1 : ℤ) ≤ r := by omega
  have h₀ : i₀ = (core).i₀ r pq hr := by
    rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₀]
  have h₁ : i₁ = (core).i₁ pq := by
    rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₁]
  have h₂ : i₂ = (core).i₂ pq := by
    rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₂]
  have h₃ : i₃ = (core).i₃ r pq hr := by
    rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₃]
    dsimp only [i₃, r, pq]
    congr 1
    omega
  have hn : n₁ = (core).deg pq := by
    rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_deg]
  have hn₁ : n₀ + 1 = n₁ := by omega
  have hn₂ : n₁ + 1 = n₂ := by omega
  exact Y.spectralSequencePageXIso core r hr pq
    i₀ i₁ i₂ i₃ h₀ h₁ h₂ h₃ n₀ n₁ n₂ hn
      (hn₁ := hn₁) (hn₂ := hn₂)

/-- First-page homology as the second-page interval coordinate.

The homology of the first page at `(p, q)` is isomorphic to the same four-cut spectral object
that defines `B.partialTotalSpectralSequencePageTwoCoordinate p q`. The isomorphism comes from
homology data for the transition from page one to page two. -/
noncomputable def partialTotalSpectralSequencePageOneHomologyCoordinateIso
    (p q : ℕ) :
    ((B.partialTotalSpectralObject.spectralSequence core).page (1 : ℤ)).homology
        (p, q) ≅
      B.partialTotalSpectralSequencePageTwoCoordinate p q := by
  let Y := B.partialTotalSpectralObject
  let E := Y.spectralSequence core
  let pq : ℕ × ℕ := (p, q)
  let c₁ := ComplexShape.spectralSequenceNat ⟨(-1 : ℤ), 0⟩
  let pqPrev : ℕ × ℕ := c₁.prev pq
  let pqNext : ℕ × ℕ := c₁.next pq
  have hpq : c₁.prev pq = pqPrev := rfl
  have hpq' : c₁.next pq = pqNext := rfl
  let r : ℤ := 1
  let r' : ℤ := 2
  have hrr' : r + 1 = r' := by
    dsimp only [r, r']
    omega
  have hr : (1 : ℤ) ≤ r := by
    dsimp only [r]
    omega
  have hr' : (1 : ℤ) ≤ r' := by
    dsimp only [r']
    omega
  let i₀' : EInt := (((p : ℤ) - 2 : ℤ) : EInt)
  let i₀ : EInt := (((p : ℤ) - 1 : ℤ) : EInt)
  let i₁ : EInt := (((p : ℤ) - 1 : ℤ) : EInt)
  let i₂ : EInt := ((p : ℤ) : EInt)
  let i₃ : EInt := ((p : ℤ) : EInt)
  let i₃' : EInt := (((p : ℤ) + 1 : ℤ) : EInt)
  let n₀ : ℤ := -(p : ℤ) - (q : ℤ) - 1
  let n₁ : ℤ := -(p : ℤ) - (q : ℤ)
  let n₂ : ℤ := -(p : ℤ) - (q : ℤ) + 1
  have hi₀' : i₀' = (core).i₀ r' pq hr' := by
    rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₀]
  have hi₀ : i₀ = (core).i₀ r pq hr := by
    rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₀]
  have hi₁ : i₁ = (core).i₁ pq := by
    rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₁]
  have hi₂ : i₂ = (core).i₂ pq := by
    rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₂]
  have hi₃ : i₃ = (core).i₃ r pq hr := by
    rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₃]
    dsimp only [i₃, r, pq]
    congr 1
    omega
  have hi₃' : i₃' = (core).i₃ r' pq hr' := by
    rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_i₃]
    dsimp only [i₃', r', pq]
    congr 1
    omega
  have hn : n₁ = (core).deg pq := by
    rw [CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat_deg]
  have hn₁ : n₀ + 1 = n₁ := by
    dsimp only [n₀, n₁]
    omega
  have hn₂ : n₁ + 1 = n₂ := by
    dsimp only [n₁, n₂]
  let D :=
    Y.spectralSequenceHomologyData core
      r r' hrr' hr pqPrev pq pqNext hpq hpq'
      i₀' i₀ i₁ i₂ i₃ i₃'
      hi₀' hi₀ hi₁ hi₂ hi₃ hi₃'
      n₀ n₁ n₂ hn hn₁ hn₂
  exact
    (E.page r).homologyIsoSc' pqPrev pq pqNext hpq hpq' ≪≫
      D.left.homologyIso

/-- First-page homology identifies with the second-page object.

For natural `p` and `q`, identify first-page homology at `(p, q)` and the second-page object
there through their common spectral interval coordinate. This gives `H(E¹)_(p,q) ≅ E²_(p,q)`. -/
noncomputable def partialTotalSpectralSequencePageOneTwoIso (p q : ℕ) :
    ((B.partialTotalSpectralObject.spectralSequence core).page 1).homology
        (p, q) ≅
      ((B.partialTotalSpectralObject.spectralSequence core).page 2).X
        (p, q) :=
  B.partialTotalSpectralSequencePageOneHomologyCoordinateIso p q ≪≫
    (B.partialTotalSpectralSequencePageTwoIso p q).symm

/-- Zero-column page transition respects the common interval coordinate.

At `(0, q)`, the first-page-to-second-page isomorphism followed by the second-page interval
coordinate equals the first-page homology coordinate into that same interval object. -/
theorem
    partialTotalSpectralSequencePageOneTwoIso_zero_hom_comp_pageTwoIso_hom
    (q : ℕ) :
    (B.partialTotalSpectralSequencePageOneTwoIso 0 q).hom ≫
        (B.partialTotalSpectralSequencePageTwoIso 0 q).hom =
      (B.partialTotalSpectralSequencePageOneHomologyCoordinateIso 0 q).hom := by
  change
    ((B.partialTotalSpectralSequencePageOneHomologyCoordinateIso 0 q).hom ≫
        (B.partialTotalSpectralSequencePageTwoIso 0 q).inv) ≫
          (B.partialTotalSpectralSequencePageTwoIso 0 q).hom = _
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- Second page as horizontal homology of vertical homology.

For natural `p` and `q`, `E²_(p,q)` is isomorphic to `H_p(B.verticalHomologyComplex q)`. The
isomorphism passes through first-page homology, restricts to fixed vertical degree `q`, and
applies the complex isomorphism that removes the first-page horizontal sign. -/
noncomputable def partialTotalSecondPageVerticalHomologyIso (p q : ℕ) :
    ((B.partialTotalSpectralObject.spectralSequence core).page 2).X
        (p, q) ≅
      (B.verticalHomologyComplex q).homology p :=
  (B.partialTotalSpectralSequencePageOneTwoIso p q).symm ≪≫
    (B.partialTotalFirstPageRowRestrictionHomologyIso p q).symm ≪≫
    HomologicalComplex.homologyMapIso
      (B.partialTotalFirstPageVerticalHomologyIso q) p

/-- Factorization of the second-page iterated-homology coordinate.

The forward map from `E²_(p,q)` to `H_p(B.verticalHomologyComplex q)` is the inverse page
transition, followed by the inverse fixed-row restriction homology coordinate, followed by the
homology map of `B.partialTotalFirstPageVerticalHomologyIso q`. -/
@[reassoc]
theorem partialTotalSecondPageVerticalHomologyIso_hom (p q : ℕ) :
    (B.partialTotalSecondPageVerticalHomologyIso p q).hom =
      (B.partialTotalSpectralSequencePageOneTwoIso p q).inv ≫
        (B.partialTotalFirstPageRowRestrictionHomologyIso p q).inv ≫
        HomologicalComplex.homologyMap
          (B.partialTotalFirstPageVerticalHomologyIso q).hom p :=
  rfl


end HomologicalComplex₂

end
