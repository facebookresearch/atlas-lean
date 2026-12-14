/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalFirstPageBandReader

/-!
# Equality of the shifted and translated original column readers

The native shift and translated-row homology comparisons are characterized
by the same original cycle coordinate. The chain phase p times (n-p)
therefore multiplies the phase-free translated reader. In total degree
p+q this is exactly the original p times q phase.

The original identity-ended E column, adjacent quotient and band charts
then identify the shifted reader with the actual physical cochain reader.
Only native homology projections and the original quotient coordinates
are used; no comparison equality is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

universe uC vC

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ i r : ℤ, r < 0 → IsZero ((M.X i).X r))

local notation "B" p => productTotalNativeBand M hneg p (p + 1)
local notation "L" p => productTotalOriginalColumn M p
local notation "T" p => (M.resolutionLayerTranslatedRow (p : ℤ)).unop
local notation "u" p n => ((p : ℤ) * (n - (p : ℤ))).negOnePow

private def shiftedAtDegree (p : ℕ) (n : ℤ) :
    (B p).homology n ≅ (L p).homology (n - (p : ℤ)) :=
  (HomologicalComplex.homologyFunctor C (.up ℤ) n).mapIso
      (productTotalNativeBandColumnShiftIso M hneg p) ≪≫
    (CochainComplex.ShiftSequence.shiftIso C (-(p : ℤ)) n
      (n - (p : ℤ)) (by omega)).app (L p)

private def translatedAtDegree (p : ℕ) (n : ℤ) :
    (B p).homology n ≅ (L p).homology (n - (p : ℤ)) :=
  (HomologicalComplex.homologyFunctor C (.up ℤ) n).mapIso
      (productTotalNativeBandTranslatedRowIso M hneg p) ≪≫
    M.dualResolutionTranslatedRowHomologyIso (p : ℤ) n

private theorem translatedCycles_i (p : ℕ) (n : ℤ) :
    (M.dualResolutionTranslatedRowCyclesIso (p : ℤ) n).hom ≫
        (L p).iCycles (n - (p : ℤ)) = (T p).iCycles n := by
  dsimp only [dualResolutionTranslatedRowCyclesIso]
  rw [HomologicalComplex.restrictionCyclesIso_hom_iCycles]
  simp only [HomologicalComplex.restrictionXIso, eqToIso_refl, Iso.refl_hom,
    Category.comp_id]

private theorem translated_homologyπ (p : ℕ) (n : ℤ) :
    (T p).homologyπ n ≫ (M.dualResolutionTranslatedRowHomologyIso (p : ℤ) n).hom =
      (M.dualResolutionTranslatedRowCyclesIso (p : ℤ) n).hom ≫
        (L p).homologyπ (n - (p : ℤ)) := by
  let e := (ComplexShape.integerDownTranslateEmbedding (p : ℤ)).op
  have h := (L p).homologyπ_restrictionHomologyIso_hom e
    (n - 1) n (n + 1) (CochainComplex.prev ℤ n) (CochainComplex.next ℤ n)
    (show e.f (n - 1) = (n - 1) - (p : ℤ) from rfl)
    (show e.f n = n - (p : ℤ) from rfl)
    (show e.f (n + 1) = (n + 1) - (p : ℤ) from rfl)
    (by rw [CochainComplex.prev]; omega) (by rw [CochainComplex.next]; omega)
  simpa only [dualResolutionTranslatedRowHomologyIso,
    dualResolutionTranslatedRowCyclesIso] using h

private theorem translatedBandCycles_i (p : ℕ) (n : ℤ) :
    (HomologicalComplex.cyclesMap (productTotalNativeBandTranslatedRowIso M hneg p).hom n ≫
        (M.dualResolutionTranslatedRowCyclesIso (p : ℤ) n).hom) ≫
        (L p).iCycles (n - (p : ℤ)) =
      (B p).iCycles n ≫ Pi.π
        (fun k : Pi.finiteBandIndex p (p + 1) => productTotalNatFamily M n k.1.val)
        (productTotalAdjacentBandIndex p) := by
  rw [Category.assoc, translatedCycles_i, HomologicalComplex.cyclesMap_i,
    productTotalNativeBandTranslatedRowIso_hom_f]

private theorem translatedBand_homologyπ (p : ℕ) (n : ℤ) :
    (B p).homologyπ n ≫ (translatedAtDegree M hneg p n).hom =
      HomologicalComplex.cyclesMap (productTotalNativeBandTranslatedRowIso M hneg p).hom n ≫
        (M.dualResolutionTranslatedRowCyclesIso (p : ℤ) n).hom ≫
        (L p).homologyπ (n - (p : ℤ)) := by
  have h := congrArg
    (fun f => f ≫ (M.dualResolutionTranslatedRowHomologyIso (p : ℤ) n).hom)
    (HomologicalComplex.homologyπ_naturality
      (productTotalNativeBandTranslatedRowIso M hneg p).hom n)
  calc
    _ = HomologicalComplex.cyclesMap
        (productTotalNativeBandTranslatedRowIso M hneg p).hom n ≫
        (T p).homologyπ n ≫
        (M.dualResolutionTranslatedRowHomologyIso (p : ℤ) n).hom := by
      simpa only [translatedAtDegree, Iso.trans_hom, Functor.mapIso_hom,
        Category.assoc] using h
    _ = _ := by rw [translated_homologyπ]

private theorem shiftedAtDegree_hom (p : ℕ) (n : ℤ) :
    (shiftedAtDegree M hneg p n).hom = u p n • (translatedAtDegree M hneg p n).hom := by
  let φ := (productTotalNativeBandColumnShiftIso M hneg p).hom
  let f := (B p).iCycles n ≫ φ.f n
  let r := HomologicalComplex.cyclesMap
    (productTotalNativeBandTranslatedRowIso M hneg p).hom n ≫
    (M.dualResolutionTranslatedRowCyclesIso (p : ℤ) n).hom
  let j := (n + 1) - (p : ℤ)
  let e := (CochainComplex.ShiftSequence.shiftIso C (-(p : ℤ)) n
    (n - (p : ℤ)) (by omega)).app (L p)
  have hf : f ≫ ((L p)⟦-(p : ℤ)⟧).d n (n + 1) = 0 := by
    dsimp only [f]
    rw [Category.assoc, φ.comm n (n + 1), ← Category.assoc,
      HomologicalComplex.iCycles_d, zero_comp]
  have hc : HomologicalComplex.cyclesMap φ n =
      ((L p)⟦-(p : ℤ)⟧).liftCycles f (n + 1) (CochainComplex.next ℤ n) hf := by
    apply (cancel_mono (((L p)⟦-(p : ℤ)⟧).iCycles n)).1
    rw [HomologicalComplex.cyclesMap_i, HomologicalComplex.liftCycles_i]
  have hcoord :
      f ≫ ((L p).shiftFunctorObjXIso (-(p : ℤ)) n (n - (p : ℤ)) (by omega)).hom =
        u p n • ((B p).iCycles n ≫ Pi.π
          (fun k : Pi.finiteBandIndex p (p + 1) => productTotalNatFamily M n k.1.val)
          (productTotalAdjacentBandIndex p)) := by
    simp only [f, φ, productTotalNativeBandColumnShiftIso_hom_f,
      productTotalBandColumnComponentIso, Iso.trans_hom, Iso.symm_hom,
      productUniqueIso_hom, Linear.comp_units_smul, Linear.units_smul_comp,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hj : (ComplexShape.up ℤ).next (n - (p : ℤ)) = j := by
    rw [CochainComplex.next]
    dsimp only [j]
    omega
  have hg :
      (f ≫ ((L p).shiftFunctorObjXIso (-(p : ℤ)) n (n - (p : ℤ)) (by omega)).hom) ≫
        (L p).d (n - (p : ℤ)) j = 0 := by
    rw [hcoord, ← translatedBandCycles_i M hneg p n]
    simp only [r, Linear.units_smul_comp, Category.assoc,
      HomologicalComplex.iCycles_d, comp_zero, smul_zero]
  have hshift := CochainComplex.liftCycles_shift_homologyπ (L p)
    (n := -(p : ℤ)) (i := n) f (n + 1) (CochainComplex.next ℤ n) hf
    (n - (p : ℤ)) (by omega) j hj
  have hshift' := congrArg (fun f => f ≫ e.hom) hshift
  have hformula :
      ((L p)⟦-(p : ℤ)⟧).liftCycles f (n + 1) (CochainComplex.next ℤ n) hf ≫
        ((L p)⟦-(p : ℤ)⟧).homologyπ n ≫ e.hom =
      (L p).liftCycles
        (f ≫ ((L p).shiftFunctorObjXIso (-(p : ℤ)) n (n - (p : ℤ)) (by omega)).hom)
        j hj hg ≫ (L p).homologyπ (n - (p : ℤ)) := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Category.comp_id] using hshift'
  have hlift :
      (L p).liftCycles
        (f ≫ ((L p).shiftFunctorObjXIso (-(p : ℤ)) n (n - (p : ℤ)) (by omega)).hom)
        j hj hg = u p n • r := by
    apply (cancel_mono ((L p).iCycles (n - (p : ℤ)))).1
    rw [HomologicalComplex.liftCycles_i, Linear.units_smul_comp,
      hcoord, translatedBandCycles_i]
  apply (cancel_epi ((B p).homologyπ n)).1
  rw [Linear.comp_units_smul]
  calc
    _ = HomologicalComplex.cyclesMap φ n ≫
        ((L p)⟦-(p : ℤ)⟧).homologyπ n ≫ e.hom := by
      simpa only [shiftedAtDegree, Iso.trans_hom, Functor.mapIso_hom, Category.assoc] using
        congrArg (fun f => f ≫ e.hom) (HomologicalComplex.homologyπ_naturality φ n)
    _ = (L p).liftCycles
        (f ≫ ((L p).shiftFunctorObjXIso (-(p : ℤ)) n (n - (p : ℤ)) (by omega)).hom)
        j hj hg ≫ (L p).homologyπ (n - (p : ℤ)) := by
      rw [hc]
      exact hformula
    _ = (u p n • r) ≫ (L p).homologyπ (n - (p : ℤ)) := by rw [hlift]
    _ = u p n • ((B p).homologyπ n ≫ (translatedAtDegree M hneg p n).hom) := by
      simpa only [Linear.units_smul_comp, r, Category.assoc] using
        congrArg (fun f => u p n • f) (translatedBand_homologyπ M hneg p n).symm

private def translatedTarget (p : ℕ) (n q : ℤ) (hn : n - (p : ℤ) = q) :
    (B p).homology n ≅ (L p).homology q :=
  translatedAtDegree M hneg p n ≪≫ eqToIso (congrArg (L p).homology hn)

private def shiftedTarget (p : ℕ) (n q : ℤ) (hn : n - (p : ℤ) = q) :
    (B p).homology n ≅ (L p).homology q :=
  (HomologicalComplex.homologyFunctor C (.up ℤ) n).mapIso
      (productTotalNativeBandColumnShiftIso M hneg p) ≪≫
    (CochainComplex.ShiftSequence.shiftIso C (-(p : ℤ)) n q (by omega)).app (L p)

private theorem shiftedTarget_eq (p : ℕ) (n q : ℤ) (hn : n - (p : ℤ) = q) :
    shiftedTarget M hneg p n q hn =
      shiftedAtDegree M hneg p n ≪≫ eqToIso (congrArg (L p).homology hn) := by
  cases hn
  simp only [shiftedTarget, shiftedAtDegree, eqToIso_refl, Iso.trans_refl]

private theorem shiftedTarget_hom (p : ℕ) (n q : ℤ) (hn : n - (p : ℤ) = q) :
    (shiftedTarget M hneg p n q hn).hom = u p n • (translatedTarget M hneg p n q hn).hom := by
  rw [shiftedTarget_eq]
  simp only [Iso.trans_hom, translatedTarget, Iso.trans_hom]
  rw [shiftedAtDegree_hom, Linear.units_smul_comp]

private theorem translatedTarget_index (p : ℕ) (n m q : ℤ)
    (hn : n - (p : ℤ) = q) (hm : m - (p : ℤ) = q) (h : n = m) :
    (eqToIso (congrArg (B p).homology h)).hom ≫
        (translatedTarget M hneg p m q hm).hom =
      (translatedTarget M hneg p n q hn).hom := by
  cases h
  simp only [eqToIso_refl, Iso.refl_hom, Category.id_comp]

@[reassoc]
private theorem translated_sum_order (p : ℕ) (q : ℤ) :
    (eqToIso (congrArg (B p).homology
      (show q + (p : ℤ) = (p : ℤ) + q from add_comm _ _))).inv ≫
        (productTotalBandOriginalRowAtSumIso M hneg p q).hom =
      (productTotalNativeBandTranslatedRowHomologyIso M hneg p q).hom := by
  have h := translatedTarget_index M hneg p ((p : ℤ) + q) (q + (p : ℤ)) q
    (by omega) (by omega) (add_comm _ _)
  simpa only [translatedTarget, translatedAtDegree,
    productTotalBandOriginalRowAtSumIso, productTotalNativeBandTranslatedRowHomologyIso,
    Iso.trans_hom, Functor.mapIso_hom, Category.assoc] using h

private theorem shifted_sum_hom (p : ℕ) (q : ℤ) :
    (shiftedTarget M hneg p ((p : ℤ) + q) q (by omega)).hom =
      ((p : ℤ) * q).negOnePow •
        (productTotalNativeBandTranslatedRowHomologyIso M hneg p q).hom := by
  rw [shiftedTarget_hom]
  simp only [translatedTarget, translatedAtDegree,
    productTotalNativeBandTranslatedRowHomologyIso, Iso.trans_hom,
    Functor.mapIso_hom, Category.assoc, add_sub_cancel_left]

private theorem nativeE1_shift_hom (p : ℕ) (q : ℤ) :
    (productTotalNativeE1ColumnOriginalRowIso M hneg p q).hom =
      ((p : ℤ) * q).negOnePow •
        ((productTotalNativeE1ColumnBandIso M hneg p ((p : ℤ) + q)).hom ≫
          (productTotalNativeBandTranslatedRowHomologyIso M hneg p q).hom) := by
  calc
    _ = (productTotalNativeE1ColumnBandIso M hneg p ((p : ℤ) + q)).hom ≫
        (shiftedTarget M hneg p ((p : ℤ) + q) q (by omega)).hom := by
      simp only [productTotalNativeE1ColumnOriginalRowIso, shiftedTarget,
        Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    _ = _ := by rw [shifted_sum_hom, Linear.comp_units_smul]

private theorem nativeE1_physical_hom (p : ℕ) (q : ℤ) :
    (productTotalNativeE1ColumnPhysicalIso M hneg p q).hom =
      (productTotalNativeE1ColumnBandIso M hneg p ((p : ℤ) + q)).hom ≫
        (productTotalNativeBandTranslatedRowHomologyIso M hneg p q).hom ≫
        (M.dualResolutionRowHomologyTermIso (p : ℤ) q).hom ≫
          (((p : ℤ) * q).negOnePow • 𝟙 _) := by
  simp only [productTotalNativeE1ColumnPhysicalIso,
    productTotalKernelFirstPagePrimitiveColumnIso,
    productTotalKernelFirstPageBandPhysicalIso_hom_phase,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Category.assoc, Iso.inv_hom_id_assoc, translated_sum_order_assoc]

/-- The native shifted-column reader is exactly the original physical cochain band reader,
after the native row homology-unop label. -/
theorem productTotalNativeE1ColumnPhysicalIso_eq_shiftReader (p : ℕ) (q : ℤ) :
    productTotalNativeE1ColumnPhysicalIso M hneg p q =
      productTotalNativeE1ColumnOriginalRowIso M hneg p q ≪≫
        M.dualResolutionRowHomologyTermIso (p : ℤ) q := by
  apply Iso.ext
  simp only [nativeE1_physical_hom, Iso.trans_hom, nativeE1_shift_hom,
    Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc,
    Category.comp_id]

/-- The actual first-page band component uses the original shifted native column reader. -/
theorem productTotalKernelFirstPageBandPhysicalIso_eq_shiftReader (p : ℕ) (q : ℤ) :
    productTotalKernelFirstPageBandPhysicalIso M hneg p q =
      productTotalKernelFirstPagePrimitiveColumnIso M hneg p q ≪≫
        productTotalNativeE1ColumnOriginalRowIso M hneg p q ≪≫
        M.dualResolutionRowHomologyTermIso (p : ℤ) q := by
  apply Iso.ext
  apply (cancel_epi (productTotalKernelFirstPagePrimitiveColumnIso M hneg p q).inv).1
  simpa only [productTotalNativeE1ColumnPhysicalIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id_assoc] using
      congrArg Iso.hom (productTotalNativeE1ColumnPhysicalIso_eq_shiftReader M hneg p q)

/-- The actual native first-page cochain component has the original shifted-column factorization. -/
theorem productTotalKernelFirstPagePhysicalRowIso_hom_f_shiftReader (p : ℕ) (q : ℤ) :
    (productTotalKernelFirstPagePhysicalRowIso M hneg q).hom.f (p : ℤ) =
      (productTotalKernelFirstPagePrimitiveColumnIso M hneg p q).hom ≫
        (productTotalNativeE1ColumnOriginalRowIso M hneg p q).hom ≫
        (M.dualResolutionRowHomologyTermIso (p : ℤ) q).hom := by
  simpa only [productTotalKernelFirstPageBandPhysicalIso_hom_eq, Iso.trans_hom] using
    congrArg Iso.hom (productTotalKernelFirstPageBandPhysicalIso_eq_shiftReader M hneg p q)

end HomologicalComplex₂

