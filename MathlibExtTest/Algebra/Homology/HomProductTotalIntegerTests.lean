/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomProductTotalInterchange
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Tactic

/-!
# Integer coefficients in a genuinely nonnegative product total

The resolution row is the integer extension of a nonnegative chain complex.
All nonnegative terms are lifted integers, with its only differential at1→0
multiplication by2. The other axis has the same row at every integer and its
only differential at1→0 is the row identity. Thus the physical total has
horizontal identity and vertical multiplication by2, with its native signs.

Raw cochains are built by totalDesc in the opposite category before using the
Hom-total comparison. Readers use the native source-singleton and extension
coordinates. Domains0,1 and−1 distinguish (-1)^(i*r) from a sign depending on
cochain degree. A separately assembled row product tests the inverse map.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
open CochainComplex.HomComplex HomologicalComplex₂
universe w

namespace MathlibExtTest.HomProductTotalInteger

private abbrev C := ModuleCat.{w} ℤ
private abbrev N : C := ModuleCat.of ℤ (ULift.{w} ℤ)
private def scalar (k : ℤ) : N ⟶ N := k • 𝟙 N

private lemma scalar_apply (k : ℤ) (x : ULift.{w} ℤ) :
    ((scalar k).hom x).down = k * x.down := by
  change (k • x).down = k * x.down
  rfl

private def Rnat : ChainComplex Cᵒᵖ ℕ where
  X _ := op N
  d r s := if r = 1 ∧ s = 0 then (scalar 2).op else 0
  shape r s h := by
    by_cases h' : r = 1 ∧ s = 0
    · exfalso
      apply h
      change s + 1 = r
      omega
    · exact if_neg h'
  d_comp_d' r s t _ _ := by
    by_cases h₁ : r = 1 ∧ s = 0
    · have h₂ : ¬ (s = 1 ∧ t = 0) := by omega
      simp only [if_pos h₁, if_neg h₂, comp_zero]
    · simp only [if_neg h₁, zero_comp]

/-- Opposing the upward Nat embedding keeps the ordinary nonnegative integers. -/
private abbrev eR : (ComplexShape.down ℕ).Embedding (ComplexShape.down ℤ) :=
  ComplexShape.embeddingUpNat.op
private abbrev RI : ChainComplex Cᵒᵖ ℤ := Rnat.extend eR

private def K : HomologicalComplex₂ Cᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ) where
  X _ := RI
  d q q' := if q = 1 ∧ q' = 0 then 𝟙 RI else 0
  shape q q' h := by
    by_cases h' : q = 1 ∧ q' = 0
    · exfalso
      apply h
      change q' + 1 = q
      omega
    · exact if_neg h'
  d_comp_d' q q' q'' _ _ := by
    by_cases h₁ : q = 1 ∧ q' = 0
    · have h₂ : ¬ (q' = 1 ∧ q'' = 0) := by omega
      simp only [if_pos h₁, if_neg h₂, comp_zero]
    · simp only [if_neg h₁, zero_comp]

private instance : K.HasTotal (ComplexShape.down ℤ) := by
  unfold HasTotal
  infer_instance

private abbrev source (i : ℤ) : CochainComplex C ℤ :=
  (CochainComplex.singleFunctor C i).obj N
private abbrev sourceIso (i : ℤ) : (source i).X i ≅ N :=
  HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i N
private abbrev resIso (r : ℕ) : RI.X (r : ℤ) ≅ op N :=
  Rnat.extendXIso eR (by rfl)
private def writeR (r : ℕ) : N ⟶ (RI.X (r : ℤ)).unop := (resIso r).hom.unop
private def readR (r : ℕ) : (RI.X (r : ℤ)).unop ⟶ N := (resIso r).inv.unop

private lemma writeR_readR (r : ℕ) : writeR r ≫ readR r = 𝟙 N := by
  rw [writeR, readR, ← unop_comp, Iso.inv_hom_id, unop_id]

private lemma source_d_zero (i p q : ℤ) : (source i).d p q = 0 := by
  simp only [source, HomologicalComplex.single_obj_d]

private lemma negative_resolution (q r : ℤ) (hr : r < 0) :
    IsZero (((K.X q).X r).unop) := by
  have h := Rnat.isZero_extend_X eR r (fun n => by
    change (n : ℤ) ≠ r
    omega)
  exact h.unop

/-- Every raw target coordinate uses the same native extension chart, independently of θ. -/
private def raw (i n : ℤ) (r : ℕ) (k : ℤ) : Cochain (source i) (physicalProductTotal K) n :=
  Cochain.mk (fun p t hpt => if hp : p = i then
    (K.totalDesc (c₁₂ := ComplexShape.down ℤ) (fun q s hqs =>
      if hs : s = (r : ℤ) then
        (HomologicalComplex.XIsoOfEq RI hs).hom ≫
          ((HomologicalComplex.XIsoOfEq (source i) hp).hom ≫
            (sourceIso i).hom ≫ scalar k ≫ writeR r).op
      else 0)).unop
    else 0)

private lemma raw_component_at (i n : ℤ) (r : ℕ) (k : ℤ) (s : ℤ) :
    (raw i n r k).v i (i + n) rfl ≫
        physicalProductTotalπ K (i + n - s) s (i + n) (by omega) =
      if hs : s = (r : ℤ) then
        (sourceIso i).hom ≫ scalar k ≫ writeR r ≫
          (HomologicalComplex.XIsoOfEq RI hs).hom.unop
      else 0 := by
  have h := K.ι_totalDesc (c₁₂ := ComplexShape.down ℤ)
    (f := fun q t hqt => if ht : t = (r : ℤ) then
      (HomologicalComplex.XIsoOfEq RI ht).hom ≫
        ((HomologicalComplex.XIsoOfEq (source i) rfl).hom ≫
          (sourceIso i).hom ≫ scalar k ≫ writeR r).op else 0)
    (i + n - s) s (by change i + n - s + s = i + n; omega)
  by_cases hs : s = (r : ℤ)
  · simpa only [raw, Cochain.mk_v, dif_pos rfl, dif_pos hs, physicalProductTotalπ,
      unop_comp, Quiver.Hom.unop_op, HomologicalComplex.XIsoOfEq, eqToIso_refl,
      Iso.refl_hom, Category.id_comp, Category.comp_id, Category.assoc] using
        congrArg Quiver.Hom.unop h
  · simpa only [raw, Cochain.mk_v, dif_pos rfl, dif_neg hs, physicalProductTotalπ,
      unop_comp, unop_zero, HomologicalComplex.XIsoOfEq, eqToIso_refl,
      Iso.refl_hom, Category.id_comp, Category.comp_id] using
        congrArg Quiver.Hom.unop h

private lemma raw_component (i n : ℤ) (r : ℕ) (k : ℤ) :
    (raw i n r k).v i (i + n) rfl ≫
        physicalProductTotalπ K (i + n - r) r (i + n) (by omega) =
      (sourceIso i).hom ≫ scalar k ≫ writeR r := by
  have h := K.ι_totalDesc (c₁₂ := ComplexShape.down ℤ)
    (f := fun q s hqs => if hs : s = (r : ℤ) then
      (HomologicalComplex.XIsoOfEq RI hs).hom ≫
        ((HomologicalComplex.XIsoOfEq (source i) rfl).hom ≫
          (sourceIso i).hom ≫ scalar k ≫ writeR r).op else 0)
    (i + n - r) r (by change i + n - r + r = i + n; omega)
  simpa only [raw, Cochain.mk_v, dif_pos rfl, physicalProductTotalπ, unop_comp,
    Quiver.Hom.unop_op, HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id] using congrArg Quiver.Hom.unop h

/-- The total reader is built before the comparison and never uses its inverse. -/
private def totalRead (i n : ℤ) (r : ℕ) (z : Cochain (source i) (physicalProductTotal K) n) : ℤ :=
  ((z.v i (i + n) rfl ≫ physicalProductTotalπ K (i + n - r) r (i + n) (by omega) ≫
    readR r).hom ((sourceIso i).inv.hom (ULift.up 1))).down

private lemma totalRead_raw (i n : ℤ) (r : ℕ) (k : ℤ) : totalRead i n r (raw i n r k) = k := by
  have hm : (sourceIso i).inv ≫ ((raw i n r k).v i (i + n) rfl ≫
      physicalProductTotalπ K (i + n - r) r (i + n) (by omega) ≫ readR r) = scalar k := by
    rw [← Category.assoc _ _ (readR r), raw_component]
    simp only [Category.assoc, writeR_readR, Category.comp_id, Iso.inv_hom_id_assoc]
  have h := congrArg (fun f : N ⟶ N => (f.hom (ULift.up 1)).down) hm
  simpa only [totalRead, ModuleCat.hom_comp, LinearMap.comp_apply, scalar_apply, mul_one] using h

private def rowRead (i n : ℤ) (r : ℕ)
    (z : Cochain (source i) (physicalRow K r) (n - r)) : ℤ :=
  ((z.v i (i + n - r) (by omega) ≫ readR r).hom
    ((sourceIso i).inv.hom (ULift.up 1))).down

private def outputRead (i n : ℤ) (r : ℕ) (z : (rowHomProductTotal K (source i)).X n) : ℤ :=
  rowRead i n r ((rowHomTotalπ K (source i) n r).hom z)

private lemma forward_read (i n : ℤ) (r : ℕ)
    (z : Cochain (source i) (physicalProductTotal K) n) :
    outputRead i n r ((homProductTotalIso K (source i)).hom.f n |>.hom z) =
      ((i * (r : ℤ)).negOnePow : ℤ) * totalRead i n r z := by
  unfold outputRead
  rw [homProductTotalIso_hom_f]
  change rowRead i n r (((homProductTotalIsoX K (source i) n).hom ≫
    rowHomTotalπ K (source i) n r).hom z) = _
  rw [homProductTotalIsoX_π]
  unfold rowRead
  rw [homProductTotalToRows_v K (source i) n z r i (i + n - r) (by omega) (i + n) rfl]
  simp only [Linear.units_smul_comp, totalRead, ModuleCat.hom_smul, LinearMap.smul_apply,
    Units.smul_def]
  rfl

-- The cochain degree differs from the DOMAIN degree in both probes.
example : outputRead (0 : ℤ) 1 1
    ((homProductTotalIso K.{0} (source 0)).hom.f 1 |>.hom (raw 0 1 1 1)) = 1 := by
  rw [forward_read, totalRead_raw]
  norm_num

example : outputRead (1 : ℤ) 0 1
    ((homProductTotalIso K.{0} (source 1)).hom.f 0 |>.hom (raw 1 0 1 1)) = -1 := by
  rw [forward_read, totalRead_raw]
  norm_num

example : outputRead (-1 : ℤ) 2 1
    ((homProductTotalIso K.{0} (source (-1))).hom.f 2 |>.hom (raw (-1) 2 1 3)) = -3 := by
  rw [forward_read, totalRead_raw]
  norm_num

-- The same actual coordinate construction runs in a genuinely larger coefficient universe.
example : outputRead (1 : ℤ) 0 1
    ((homProductTotalIso K.{1} (source 1)).hom.f 0 |>.hom (raw 1 0 1 3)) = -3 := by
  rw [forward_read, totalRead_raw]
  norm_num

/-- This row product is assembled independently from scalar1 at its chosen coordinate. -/
private def rowPoint (i n : ℤ) (r : ℕ) (k : ℤ) : rowCochainFamily K (source i) n :=
  fun s => if hs : s = (r : ℤ) then
    Cochain.mk (fun p q hpq => if hp : p = i then
      (HomologicalComplex.XIsoOfEq (source i) hp).hom ≫ (sourceIso i).hom ≫
        scalar k ≫ writeR r ≫ (HomologicalComplex.XIsoOfEq RI hs).hom.unop
      else 0)
  else 0

private def assembledRowPoint (i n : ℤ) (r : ℕ) (k : ℤ) :
    (rowHomProductTotal K (source i)).X n :=
  (rowHomFubiniIso K (source i) n).inv.hom (rowPoint i n r k)

private lemma inverse_read (i n : ℤ) (r : ℕ) (k : ℤ) :
    totalRead i n r ((homProductTotalIso K (source i)).inv.f n |>.hom
      (assembledRowPoint i n r k)) = ((i * (r : ℤ)).negOnePow : ℤ) * k := by
  unfold assembledRowPoint
  rw [homProductTotalIso_inv_f]
  change totalRead i n r (homProductTotalFromRows K (source i) n (rowPoint i n r k)) = _
  unfold totalRead
  rw [← Category.assoc, homProductTotalFromRows_v_π]
  simp only [rowPoint, dif_pos rfl, Cochain.mk_v, HomologicalComplex.XIsoOfEq,
    eqToIso_refl, Iso.refl_hom, Category.comp_id, Linear.units_smul_comp,
    writeR_readR, ModuleCat.hom_smul, LinearMap.smul_apply, Units.smul_def,
    ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_inv_apply, scalar_apply]
  ring

example : totalRead (1 : ℤ) 0 1
    ((homProductTotalIso K.{0} (source 1)).inv.f 0 |>.hom (assembledRowPoint 1 0 1 1)) = -1 := by
  exact inverse_read 1 0 1 1

private lemma vertical_read :
    writeR 0 ≫ ((RI.d 1 0).unop) ≫ readR 1 = scalar 2 := by
  rw [RI, Rnat.extend_d_eq eR (by rfl) (by rfl)]
  simp only [unop_comp, Rnat, if_pos (by decide), writeR, readR, resIso,
    ← unop_comp, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

private lemma horizontal_id (r : ℤ) :
    (physicalRow K r).d 0 1 = 𝟙 ((physicalRow K r).X 0) := by
  change ((K.d 1 0).f r).unop = 𝟙 _
  simp only [K, if_pos (by decide), HomologicalComplex.id_f, unop_id]

/-- Source total0 maps to coordinate1 through the actual horizontal identity. -/
private lemma delta_total_read_zero (i : ℤ) (k : ℤ) :
    totalRead i (1 - i) 0 (δ (-i) (1 - i) (raw i (-i) 0 k)) = k := by
  have hp := raw_component i (-i) 0 k
  have hz := raw_component_at i (-i) 0 k (-1)
  simp only [add_neg_cancel, sub_zero] at hp
  simp only [add_neg_cancel, dif_neg (by norm_num : ¬ (-1 : ℤ) = 0)] at hz
  have hm : (δ (-i) (1 - i) (raw i (-i) 0 k)).v i 1 (by omega) ≫
      physicalProductTotalπ K 1 0 1 rfl ≫ readR 0 = (sourceIso i).hom ≫ scalar k := by
    rw [δ_v (-i) (1 - i) (by omega) (raw i (-i) 0 k) i 1 (by omega) 0 (i + 1)
      (by omega) rfl, source_d_zero, zero_comp, zero_smul, add_zero]
    rw [Category.assoc, physicalProductTotal_d_π K 0 1 rfl 1 0 (by omega)]
    simp only [comp_add, Linear.comp_units_smul, Category.assoc]
    rw [← Category.assoc _ _ ((physicalRow K 0).d 0 1), hp, hz]
    simp only [horizontal_id, Category.comp_id, zero_comp, smul_zero, add_zero,
      writeR_readR, Category.assoc]
  have hc : (sourceIso i).inv ≫ ((δ (-i) (1 - i) (raw i (-i) 0 k)).v i 1 (by omega) ≫
      physicalProductTotalπ K 1 0 1 rfl ≫ readR 0) = scalar k := by
    rw [hm, Iso.inv_hom_id_assoc]
  have h := congrArg (fun f : N ⟶ N => (f.hom (ULift.up 1)).down) hc
  have ht : i + (1 - i) = 1 := by omega
  simpa only [totalRead, ht, ModuleCat.hom_comp, LinearMap.comp_apply,
    scalar_apply, mul_one] using h

/-- The second coordinate is the actual vertical multiplication by2, with source q=0. -/
private lemma delta_total_read_one (i : ℤ) (k : ℤ) :
    totalRead i (1 - i) 1 (δ (-i) (1 - i) (raw i (-i) 0 k)) = 2 * k := by
  have hp := raw_component i (-i) 0 k
  have hz := raw_component_at i (-i) 0 k 1
  simp only [add_neg_cancel, sub_zero] at hp
  simp only [add_neg_cancel, dif_neg (by norm_num : ¬ (1 : ℤ) = 0)] at hz
  have hm : (δ (-i) (1 - i) (raw i (-i) 0 k)).v i 1 (by omega) ≫
      physicalProductTotalπ K 0 1 1 rfl ≫ readR 1 =
        (sourceIso i).hom ≫ scalar k ≫ scalar 2 := by
    rw [δ_v (-i) (1 - i) (by omega) (raw i (-i) 0 k) i 1 (by omega) 0 (i + 1)
      (by omega) rfl, source_d_zero, zero_comp, zero_smul, add_zero]
    rw [Category.assoc, physicalProductTotal_d_π K 0 1 rfl 0 1 (by omega)]
    simp only [comp_add, Linear.comp_units_smul, Int.negOnePow_zero, one_smul, Category.assoc]
    rw [← Category.assoc _ _ ((physicalRowStep K 1).f 0), hp, hz]
    simp only [zero_comp, zero_add, physicalRowStep_f, K, ← Category.assoc, vertical_read]
  have hc := congrArg (fun f => (sourceIso i).inv ≫ f) hm
  simp only [Iso.inv_hom_id_assoc] at hc
  have h := congrArg (fun f : N ⟶ N => (f.hom (ULift.up 1)).down) hc
  have ht : i + (1 - i) = 1 := by omega
  simpa only [totalRead, ht, ModuleCat.hom_comp, LinearMap.comp_apply,
    scalar_apply, mul_one] using h

example : outputRead (0 : ℤ) 1 0
    ((homProductTotalIso K.{0} (source 0)).hom.f 1 |>.hom
      (δ 0 1 (raw 0 0 0 1))) = 1 := by
  rw [forward_read, delta_total_read_zero 0 1]
  norm_num

example : outputRead (1 : ℤ) 0 1
    ((homProductTotalIso K.{0} (source 1)).hom.f 0 |>.hom
      (δ (-1) 0 (raw 1 (-1) 0 1))) = -2 := by
  rw [forward_read, delta_total_read_one 1 1]
  norm_num

private def sourceTriple (i : ℤ) : source i ⟶ source i := 3 • 𝟙 (source i)
private def targetDouble : K ⟶ K := 2 • 𝟙 K

/-- The input maps are genuine scalars3 and2, fixed before the comparison. -/
private lemma coefficient_input_read (i n : ℤ) (r : ℕ) (k : ℤ) :
    totalRead i n r (mapLinear (sourceTriple i) (physicalProductTotalMap targetDouble) n
      (raw i n r k)) = 6 * k := by
  unfold totalRead
  rw [mapLinear_v]
  simp only [sourceTriple, HomologicalComplex.smul_f, HomologicalComplex.id_f,
    Linear.units_smul_comp, Category.assoc]
  rw [physicalProductTotalMap_π]
  simp only [targetDouble, physicalRowMap_f, HomologicalComplex.smul_f,
    HomologicalComplex.id_f, unop_zsmul, unop_id, Category.comp_id]
  rw [raw_component]
  simp [scalar_apply, scalar, sourceIso, readR, writeR, resIso]
  ring

example : outputRead (0 : ℤ) 1 1
    ((rowHomProductMap (sourceTriple 0) targetDouble).f 1 |>.hom
      ((homProductTotalIso K.{0} (source 0)).hom.f 1 |>.hom (raw 0 1 1 1))) = 6 := by
  have h := homProductTotalIso_naturality (sourceTriple 0) targetDouble
  have hn := congrArg (fun f => f.f 1) h
  have hz := congrArg (fun f => f.hom (raw 0 1 1 1)) hn
  rw [← hz]
  rw [forward_read, coefficient_input_read]
  norm_num

example : ∀ q : ℤ, IsZero (((K.{1}.X q).X (-1)).unop) := by
  intro q
  exact negative_resolution q (-1) (by norm_num)

end MathlibExtTest.HomProductTotalInteger
