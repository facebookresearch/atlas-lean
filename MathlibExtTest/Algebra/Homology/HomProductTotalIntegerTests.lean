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
    ((scalar.{w} k).hom x).down = k * x.down := by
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
  (HomologicalComplex.single C (ComplexShape.up ℤ) i).obj N
private abbrev sourceIso (i : ℤ) : (source i).X i ≅ N :=
  HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) i N
private abbrev resIso (r : ℕ) : RI.X (r : ℤ) ≅ op N :=
  Rnat.extendXIso eR (by rfl)
private def writeR (r : ℕ) : N ⟶ (RI.X (r : ℤ)).unop := (resIso r).hom.unop
private def readR (r : ℕ) : (RI.X (r : ℤ)).unop ⟶ N := (resIso r).inv.unop

private lemma writeR_readR (r : ℕ) : writeR r ≫ readR.{w} r = 𝟙 N.{w} := by
  rw [writeR, readR.{w}, ← CategoryTheory.unop_comp, Iso.inv_hom_id, CategoryTheory.unop_id]

private lemma source_d_zero (i p q : ℤ) : (source.{w} i).d p q = 0 := by
  simp only [source.{w}, HomologicalComplex.single_obj_d]

private lemma negative_resolution (q r : ℤ) (hr : r < 0) :
    IsZero (((K.X q).X r).unop) := by
  have h := Rnat.isZero_extend_X eR r (fun n => by
    change (n : ℤ) ≠ r
    omega)
  exact h.unop

/-- Every raw.{w} target coordinate uses the same native extension chart, independently of θ. -/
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
    (raw.{w} i n r k).v i (i + n) rfl ≫
        physicalProductTotalπ K.{w} (i + n - s) s (i + n) (by omega) =
      if hs : s = (r : ℤ) then
        (sourceIso.{w} i).hom ≫ scalar.{w} k ≫ writeR r ≫
          (HomologicalComplex.XIsoOfEq RI.{w} hs).hom.unop
      else 0 := by
  have h := K.ι_totalDesc (c₁₂ := ComplexShape.down ℤ)
    (f := fun q t hqt => if ht : t = (r : ℤ) then
      (HomologicalComplex.XIsoOfEq RI.{w} ht).hom ≫
        ((HomologicalComplex.XIsoOfEq (source.{w} i) rfl).hom ≫
          (sourceIso.{w} i).hom ≫ scalar.{w} k ≫ writeR r).op else 0)
    (i + n - s) s (by change i + n - s + s = i + n; omega)
  dsimp only [raw.{w}, Cochain.mk_v]
  rw [dite_eq_left rfl]
  by_cases hs : s = (r : ℤ)
  · rw [dite_eq_left hs]
    have hu := congrArg Quiver.Hom.unop h
    rw [dite_eq_left hs] at hu
    simpa only [physicalProductTotalπ,
      CategoryTheory.unop_comp, Quiver.Hom.unop_op, HomologicalComplex.XIsoOfEq, eqToIso_refl,
      Iso.refl_hom, Category.id_comp, Category.comp_id, Category.assoc] using hu
  · rw [dite_eq_right hs]
    have hu := congrArg Quiver.Hom.unop h
    rw [dite_eq_right hs] at hu
    simpa only [physicalProductTotalπ,
      CategoryTheory.unop_comp, CategoryTheory.unop_zero, HomologicalComplex.XIsoOfEq, eqToIso_refl,
      Iso.refl_hom, Category.id_comp, Category.comp_id] using hu

private lemma raw_component (i n : ℤ) (r : ℕ) (k : ℤ) :
    (raw.{w} i n r k).v i (i + n) rfl ≫
        physicalProductTotalπ K.{w} (i + n - r) r (i + n) (by omega) =
      (sourceIso.{w} i).hom ≫ scalar.{w} k ≫ writeR r := by
    simpa only [dite_true, HomologicalComplex.XIsoOfEq, eqToIso_refl,
    Iso.refl_hom, CategoryTheory.unop_id, Category.comp_id] using raw_component_at i n r k (r : ℤ)

private lemma raw_component_at_degree (i n t : ℤ) (hit : i + n = t)
    (r : ℕ) (k : ℤ) (s : ℤ) :
    (raw.{w} i n r k).v i t hit ≫ physicalProductTotalπ K.{w} (t - s) s t (by omega) =
      if hs : s = (r : ℤ) then
        (sourceIso.{w} i).hom ≫ scalar.{w} k ≫ writeR r ≫
          (HomologicalComplex.XIsoOfEq RI.{w} hs).hom.unop
      else 0 := by
  subst t
  exact raw_component_at i n r k s

private lemma raw_component_in_degree (i n t : ℤ) (hit : i + n = t)
    (r : ℕ) (k : ℤ) :
    (raw.{w} i n r k).v i t hit ≫ physicalProductTotalπ K.{w} (t - r) r t (by omega) =
      (sourceIso.{w} i).hom ≫ scalar.{w} k ≫ writeR r := by
  subst t
  exact raw_component i n r k

/-- The total reader is built before the comparison and never uses its inverse. -/
private def totalRead (i n : ℤ) (r : ℕ) (z : Cochain (source i) (physicalProductTotal K) n) : ℤ :=
  ((z.v i (i + n) rfl ≫ physicalProductTotalπ K (i + n - r) r (i + n) (by omega) ≫
    readR r).hom ((sourceIso i).inv.hom (ULift.up 1))).down

private lemma totalRead_in_degree (i n t : ℤ) (hit : i + n = t) (r : ℕ)
    (z : Cochain (source.{w} i) (physicalProductTotal K.{w}) n) :
    totalRead.{w} i n r z =
      ((z.v i t hit ≫ physicalProductTotalπ K.{w} (t - r) r t (by omega) ≫
        readR.{w} r).hom ((sourceIso.{w} i).inv.hom (ULift.up 1))).down := by
  subst t
  rfl

private lemma totalRead_raw (i n : ℤ) (r : ℕ) (k : ℤ) : totalRead.{w} i n r (raw.{w} i n r k) = k := by
  let rr : (physicalRow K.{w} r).X (i + n - r) ⟶ N.{w} := readR.{w} r
  have hp := congrArg
    (fun f : (source.{w} i).X i ⟶ (physicalRow K.{w} r).X (i + n - r) =>
      (sourceIso.{w} i).inv ≫ f ≫ rr) (raw_component i n r k)
  have hm : (sourceIso.{w} i).inv ≫ ((raw.{w} i n r k).v i (i + n) rfl ≫
      physicalProductTotalπ K.{w} (i + n - r) r (i + n) (by omega) ≫ rr) = scalar.{w} k := by
    simpa only [rr, Category.assoc, writeR_readR, Category.comp_id,
      Iso.inv_hom_id_assoc] using hp
  have h := congrArg (fun f : N.{w} ⟶ N.{w} => (f.hom (ULift.up 1)).down) hm
  have hv : totalRead.{w} i n r (raw.{w} i n r k) = ((scalar.{w} k).hom (ULift.up 1)).down := by
    simpa only [totalRead.{w}, rr, ModuleCat.hom_comp, LinearMap.comp_apply] using h
  exact hv.trans ((scalar_apply k (ULift.up 1)).trans (mul_one k))

private def rowRead (i n : ℤ) (r : ℕ)
    (z : Cochain (source i) (physicalRow K r) (n - r)) : ℤ :=
  ((z.v i (i + n - r) (by omega) ≫ readR r).hom
    ((sourceIso i).inv.hom (ULift.up 1))).down

private def outputRead (i n : ℤ) (r : ℕ) (z : (rowHomProductTotal K (source i)).X n) : ℤ :=
  rowRead i n r ((rowHomTotalπ K (source i) n r).hom z)

private lemma unit_smul_down {M : C.{w}} (u : ℤˣ) (f : M ⟶ N.{w}) (x : M) :
    ((u • f).hom x).down = (u : ℤ) * (f.hom x).down := by
  calc
    ((u • f).hom x).down = (((u : ℤ) • f.hom x) : ULift.{w} ℤ).down := by
      simp only [Units.smul_def, ModuleCat.hom_zsmul, LinearMap.smul_apply]
    _ = (u : ℤ) * (f.hom x).down := rfl

private lemma forward_read (i n : ℤ) (r : ℕ)
    (z : Cochain (source.{w} i) (physicalProductTotal K.{w}) n) :
    outputRead.{w} i n r ((homProductTotalIso K.{w} (source.{w} i)).hom.f n |>.hom z) =
      ((i * (r : ℤ)).negOnePow : ℤ) * totalRead.{w} i n r z := by
  unfold outputRead.{w}
  rw [homProductTotalIso_hom_f]
  change rowRead.{w} i n r (((homProductTotalIsoX K.{w} (source.{w} i) n).hom ≫
    rowHomTotalπ K.{w} (source.{w} i) n r).hom z) = _
  rw [homProductTotalIsoX_π]
  unfold rowRead.{w}
  rw [homProductTotalToRows_v K.{w} (source.{w} i) n z r i (i + n - r) (by omega) (i + n) rfl]
  let rr : (physicalRow K.{w} r).X (i + n - r) ⟶ N.{w} := readR.{w} r
  have hs := Linear.units_smul_comp ((i * (r : ℤ)).negOnePow)
    (z.v i (i + n) rfl ≫ physicalProductTotalπ K.{w} (i + n - r) r (i + n) (by omega)) rr
  have he := congrArg
    (fun f : (source.{w} i).X i ⟶ N.{w} => (f.hom ((sourceIso.{w} i).inv.hom (ULift.up 1))).down) hs
  have hv := unit_smul_down ((i * (r : ℤ)).negOnePow)
    (z.v i (i + n) rfl ≫ physicalProductTotalπ K.{w} (i + n - r) r (i + n) (by omega) ≫ rr)
    ((sourceIso.{w} i).inv.hom (ULift.up 1))
  simpa only [rr, Category.assoc, totalRead.{w}] using he.trans hv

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
    totalRead.{w} i n r ((homProductTotalIso K.{w} (source.{w} i)).inv.f n |>.hom
      (assembledRowPoint.{w} i n r k)) = ((i * (r : ℤ)).negOnePow : ℤ) * k := by
  unfold assembledRowPoint.{w}
  rw [homProductTotalIso_inv_f]
  have hc : (homProductTotalIsoX K.{w} (source.{w} i) n).inv.hom
      ((rowHomFubiniIso K.{w} (source.{w} i) n).inv.hom (rowPoint.{w} i n r k)) =
        homProductTotalFromRows K.{w} (source.{w} i) n (rowPoint.{w} i n r k) := by
    have hr : (rowHomFubiniIso K.{w} (source.{w} i) n).hom.hom
        ((rowHomFubiniIso K.{w} (source.{w} i) n).inv.hom (rowPoint.{w} i n r k)) = rowPoint.{w} i n r k := by
      simpa only [AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, AddCommGrpCat.hom_id,
        AddMonoidHom.id_apply] using
          congrArg (fun f => f.hom (rowPoint.{w} i n r k)) (rowHomFubiniIso K.{w} (source.{w} i) n).inv_hom_id
    have he : (homProductTotalCochainEquiv K.{w} (source.{w} i) n).toAddCommGrpIso.inv.hom
        (rowPoint.{w} i n r k) =
      homProductTotalFromRows K.{w} (source.{w} i) n (rowPoint.{w} i n r k) := rfl
    simpa only [homProductTotalIsoX, Iso.trans_inv, Iso.symm_inv,
      AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply, hr, he]
  rw [hc]
  let rr : (physicalRow K.{w} r).X (i + n - r) ⟶ N.{w} := readR.{w} r
  have hp := homProductTotalFromRows_v_π K.{w} (source.{w} i) n (rowPoint.{w} i n r k)
    i (i + n - r) r (by omega)
  have hr : ((rowPoint.{w} i n r k) (r : ℤ)).v i (i + n - r) (by omega) =
      (sourceIso.{w} i).hom ≫ scalar.{w} k ≫ writeR r := by
    dsimp only [rowPoint.{w}]
    rw [dite_eq_left rfl]
    simp only [Cochain.mk_v]
    rw [dite_true]
    simp only [HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom,
      CategoryTheory.unop_id, Category.id_comp, Category.comp_id]
  have hm : (sourceIso.{w} i).inv ≫
      (homProductTotalFromRows K.{w} (source.{w} i) n (rowPoint.{w} i n r k)).v i (i + n) rfl ≫
        physicalProductTotalπ K.{w} (i + n - r) r (i + n) (by omega) ≫ rr =
      (i * (r : ℤ)).negOnePow • scalar.{w} k := by
    have h := congrArg
      (fun f : (source.{w} i).X i ⟶ (physicalRow K.{w} r).X (i + n - r) =>
        (sourceIso.{w} i).inv ≫ f ≫ rr) hp
    simpa only [hr, rr, Linear.comp_units_smul, Linear.units_smul_comp,
      Category.assoc, writeR_readR, Category.comp_id, Iso.inv_hom_id_assoc] using h
  have he := congrArg (fun f : N.{w} ⟶ N.{w} => (f.hom (ULift.up 1)).down) hm
  have hv : totalRead.{w} i n r (homProductTotalFromRows K.{w} (source.{w} i) n (rowPoint.{w} i n r k)) =
      (((i * (r : ℤ)).negOnePow • scalar.{w} k).hom (ULift.up 1)).down := by
    simpa only [totalRead.{w}, rr, ModuleCat.hom_comp, LinearMap.comp_apply] using he
  calc
    totalRead.{w} i n r (homProductTotalFromRows K.{w} (source.{w} i) n (rowPoint.{w} i n r k)) =
      (((i * (r : ℤ)).negOnePow • scalar.{w} k).hom (ULift.up 1)).down := hv
    _ = ((i * (r : ℤ)).negOnePow : ℤ) * ((scalar.{w} k).hom (ULift.up 1)).down :=
      unit_smul_down _ (scalar.{w} k) (ULift.up 1)
    _ = ((i * (r : ℤ)).negOnePow : ℤ) * k :=
      congrArg (fun x : ℤ => ((i * (r : ℤ)).negOnePow : ℤ) * x)
        ((scalar_apply k (ULift.up 1)).trans (mul_one k))

example : totalRead (1 : ℤ) 0 1
    ((homProductTotalIso K.{0} (source 1)).inv.f 0 |>.hom (assembledRowPoint 1 0 1 1)) = -1 := by
  exact inverse_read 1 0 1 1

private lemma vertical_read :
    writeR 0 ≫ ((RI.d 1 0).unop) ≫ readR.{w} 1 = scalar.{w} 2 := by
  have h := Rnat.extend_d_eq eR (i := 1) (j := 0) (by rfl) (by rfl)
  have hd : (Rnat.d 1 0).unop = scalar.{w} 2 := by
    change (if (1 : ℕ) = 1 ∧ (0 : ℕ) = 0 then (scalar.{w} 2).op else 0).unop = scalar.{w} 2
    rw [ite_eq_left (show (1 : ℕ) = 1 ∧ (0 : ℕ) = 0 by exact ⟨rfl, rfl⟩),
      Quiver.Hom.unop_op]
  have hu : (RI.d 1 0).unop = readR.{w} 0 ≫ scalar.{w} 2 ≫ writeR 1 := by
    simpa only [CategoryTheory.unop_comp, readR.{w}, writeR, resIso.{w}, hd] using congrArg Quiver.Hom.unop h
  calc
    writeR 0 ≫ ((RI.d 1 0).unop) ≫ readR.{w} 1 =
      (writeR 0 ≫ readR.{w} 0) ≫ scalar.{w} 2 ≫ (writeR 1 ≫ readR.{w} 1) := by
        simpa only [Category.assoc] using
          congrArg (fun f : (RI.X 0).unop ⟶ (RI.X 1).unop => writeR 0 ≫ f ≫ readR.{w} 1) hu
    _ = scalar.{w} 2 := by rw [writeR_readR, writeR_readR, Category.id_comp, Category.comp_id]

private lemma horizontal_id (r : ℤ) :
    (physicalRow K.{w} r).d 0 1 = 𝟙 ((physicalRow K.{w} r).X 0) := by
  change ((K.d 1 0).f r).unop = 𝟙 _
  change ((if (1 : ℤ) = 1 ∧ (0 : ℤ) = 0 then 𝟙 RI.{w} else 0).f r).unop = 𝟙 _
  rw [ite_eq_left (show (1 : ℤ) = 1 ∧ (0 : ℤ) = 0 by exact ⟨rfl, rfl⟩),
    HomologicalComplex.id_f, CategoryTheory.unop_id]

/-- Source total0 maps to coordinate1 through the actual horizontal identity. -/
private lemma delta_total_read_zero (i : ℤ) (k : ℤ) :
    totalRead.{w} i (1 - i) 0 (δ (-i) (1 - i) (raw.{w} i (-i) 0 k)) = k := by
  have hp := raw_component_in_degree i (-i) 0 (by omega) 0 k
  have hz := raw_component_at_degree i (-i) 0 (by omega) 0 k (-1)
  simp only [dite_eq_right (by norm_num : ¬ ((-1) : ℤ) = 0)] at hz
  have hm : (δ (-i) (1 - i) (raw.{w} i (-i) 0 k)).v i 1 (by omega) ≫
      physicalProductTotalπ K.{w} 1 0 1 rfl ≫ readR.{w} 0 = (sourceIso.{w} i).hom ≫ scalar.{w} k := by
    rw [δ_v (-i) (1 - i) (by omega) (raw.{w} i (-i) 0 k) i 1 (by omega) 0 (i + 1)
      (by omega) rfl, source_d_zero, zero_comp, smul_zero, add_zero]
    rw [Category.assoc, physicalProductTotal_d_π K.{w} 0 1 rfl 1 0 (by omega)]
    simp only [comp_add, Linear.comp_units_smul, Category.assoc]
    rw [← Category.assoc _ _ ((physicalRow K.{w} 0).d 0 1), hp, hz]
    simp only [horizontal_id, Category.comp_id, zero_comp, smul_zero, add_zero,
      writeR_readR, Category.assoc]
  have hc : (sourceIso.{w} i).inv ≫ ((δ (-i) (1 - i) (raw.{w} i (-i) 0 k)).v i 1 (by omega) ≫
      physicalProductTotalπ K.{w} 1 0 1 rfl ≫ readR.{w} 0) = scalar.{w} k := by
    rw [hm, Iso.inv_hom_id_assoc]
  have h := congrArg (fun f : N.{w} ⟶ N.{w} => (f.hom (ULift.up 1)).down) hc
  have ht : i + (1 - i) = 1 := by omega
  have hv : totalRead.{w} i (1 - i) 0 (δ (-i) (1 - i) (raw.{w} i (-i) 0 k)) =
      ((scalar.{w} k).hom (ULift.up 1)).down := by
    simpa only [totalRead_in_degree i (1 - i) 1 (by omega), ModuleCat.hom_comp, LinearMap.comp_apply] using h
  exact hv.trans ((scalar_apply k (ULift.up 1)).trans (mul_one k))

/-- The second coordinate is the actual vertical multiplication by2, with source.{w} q=0. -/
private lemma delta_total_read_one (i : ℤ) (k : ℤ) :
    totalRead.{w} i (1 - i) 1 (δ (-i) (1 - i) (raw.{w} i (-i) 0 k)) = 2 * k := by
  have hp := raw_component_in_degree i (-i) 0 (by omega) 0 k
  have hz := raw_component_at_degree i (-i) 0 (by omega) 0 k 1
  simp only [dite_eq_right (by norm_num : ¬ (1 : ℤ) = 0)] at hz
  have hm : (δ (-i) (1 - i) (raw.{w} i (-i) 0 k)).v i 1 (by omega) ≫
      physicalProductTotalπ K.{w} 0 1 1 rfl ≫ readR.{w} 1 =
        (sourceIso.{w} i).hom ≫ scalar.{w} k ≫ scalar.{w} 2 := by
    rw [δ_v (-i) (1 - i) (by omega) (raw.{w} i (-i) 0 k) i 1 (by omega) 0 (i + 1)
      (by omega) rfl, source_d_zero, zero_comp, smul_zero, add_zero]
    rw [Category.assoc, physicalProductTotal_d_π K.{w} 0 1 rfl 0 1 (by omega)]
    simp only [comp_add, Linear.comp_units_smul, Int.negOnePow_zero, one_smul, Category.assoc]
    rw [← Category.assoc _ _ ((physicalRowStep K.{w} 1).f 0), hp, hz]
    simp only [zero_comp, zero_add, physicalRowStep_f, K.{w}, ← Category.assoc, vertical_read]
  have hc := congrArg (fun f => (sourceIso.{w} i).inv ≫ f) hm
  simp only [Iso.inv_hom_id_assoc] at hc
  have h := congrArg (fun f : N.{w} ⟶ N.{w} => (f.hom (ULift.up 1)).down) hc
  have ht : i + (1 - i) = 1 := by omega
  have hv : totalRead.{w} i (1 - i) 1 (δ (-i) (1 - i) (raw.{w} i (-i) 0 k)) =
      ((scalar.{w} k ≫ scalar.{w} 2).hom (ULift.up 1)).down := by
    simpa only [totalRead_in_degree i (1 - i) 1 (by omega), ModuleCat.hom_comp, LinearMap.comp_apply] using h
  calc
    totalRead.{w} i (1 - i) 1 (δ (-i) (1 - i) (raw.{w} i (-i) 0 k)) =
        ((scalar.{w} k ≫ scalar.{w} 2).hom (ULift.up 1)).down := hv
    _ = ((scalar.{w} 2).hom ((scalar.{w} k).hom (ULift.up 1))).down := by
      rw [ModuleCat.hom_comp, LinearMap.comp_apply]
    _ = 2 * ((scalar.{w} k).hom (ULift.up 1)).down := scalar_apply 2 _
    _ = 2 * k := congrArg (fun x : ℤ => 2 * x) ((scalar_apply k (ULift.up 1)).trans (mul_one k))

example : outputRead (0 : ℤ) 1 0
    ((homProductTotalIso K.{0} (source 0)).hom.f 1 |>.hom
      (δ 0 1 (raw 0 0 0 1))) = 1 := by
  have hd : totalRead.{0} 0 1 0 (δ 0 1 (raw.{0} 0 0 0 1)) = 1 := by
    simpa only [neg_zero, sub_zero] using delta_total_read_zero.{0} 0 1
  rw [forward_read, hd]
  norm_num

example : outputRead (1 : ℤ) 0 1
    ((homProductTotalIso K.{0} (source 1)).hom.f 0 |>.hom
      (δ (-1) 0 (raw 1 (-1) 0 1))) = -2 := by
  have hd : totalRead.{0} 1 0 1 (δ (-1) 0 (raw.{0} 1 (-1) 0 1)) = 2 := by
    simpa only using delta_total_read_one.{0} 1 1
  rw [forward_read, hd]
  norm_num

private def sourceTriple (i : ℤ) : source i ⟶ source i := 3 • 𝟙 (source i)
private def targetDouble : K ⟶ K := 2 • 𝟙 K

private lemma sourceTriple_component (i p : ℤ) :
    (sourceTriple.{w} i).f p = (3 : ℕ) • 𝟙 ((source.{w} i).X p) := by
  simp only [sourceTriple.{w}, HomologicalComplex.nsmul_f_apply, HomologicalComplex.id_f]

private lemma targetDouble_row_component (r q : ℤ) :
    (physicalRowMap targetDouble.{w} r).f q = (2 : ℕ) • 𝟙 ((physicalRow K.{w} r).X q) := by
  simp only [targetDouble.{w}, physicalRowMap_f, HomologicalComplex.nsmul_f_apply,
    HomologicalComplex.id_f, two_nsmul, CategoryTheory.unop_add, CategoryTheory.unop_id]

private lemma nsmul_hom_down {M : C.{w}} (n : ℕ) (f : M ⟶ N.{w}) (x : M) :
    ((n • f).hom x).down = (n : ℤ) * (f.hom x).down := by
  have he : ((n • f).hom x).down = ((n • f.hom x : ULift.{w} ℤ)).down := by
    simp only [ModuleCat.hom_nsmul, LinearMap.smul_apply]
  let e : ULift.{w} ℤ ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  have hx := map_nsmul e (f.hom x) n
  have hv : ((n • f.hom x : ULift.{w} ℤ)).down = (n : ℤ) * (f.hom x).down := by
    simpa only [e, ULift.moduleEquiv_apply, nsmul_eq_mul] using hx
  exact he.trans hv

/-- The input maps are genuine scalars3 and2, fixed before the comparison. -/
private lemma coefficient_input_read (i n : ℤ) (r : ℕ) (k : ℤ) :
    totalRead.{w} i n r (mapLinear (sourceTriple.{w} i) (physicalProductTotalMap targetDouble.{w}) n
      (raw.{w} i n r k)) = 6 * k := by
  let p := physicalProductTotalπ K.{w} (i + n - r) r (i + n) (by omega)
  let z := (raw.{w} i n r k).v i (i + n) rfl
  let rr : (physicalRow K.{w} r).X (i + n - r) ⟶ N.{w} := readR.{w} r
  let d := (physicalRowMap targetDouble.{w} r).f (i + n - r)
  have ht : (physicalProductTotalMap targetDouble.{w}).f (i + n) ≫ p = p ≫ d :=
    physicalProductTotalMap_π targetDouble.{w} (i + n - r) r (i + n) (by omega)
  have hv : (mapLinear (sourceTriple.{w} i) (physicalProductTotalMap targetDouble.{w}) n
      (raw.{w} i n r k)).v i (i + n) rfl ≫ p =
        (sourceTriple.{w} i).f i ≫ z ≫ p ≫ d := by
    rw [mapLinear_v]
    simpa only [p, z, d, Category.assoc] using
      congrArg (fun f => (sourceTriple.{w} i).f i ≫ z ≫ f) ht
  have hr : z ≫ p = (sourceIso.{w} i).hom ≫ scalar.{w} k ≫ writeR r := raw_component i n r k
  have hm : (sourceIso.{w} i).inv ≫
      (mapLinear (sourceTriple.{w} i) (physicalProductTotalMap targetDouble.{w}) n
        (raw.{w} i n r k)).v i (i + n) rfl ≫ p ≫ rr = (6 : ℕ) • scalar.{w} k := by
    have hs := congrArg
      (fun f : (source.{w} i).X i ⟶ (physicalRow K.{w} r).X (i + n - r) =>
        (sourceIso.{w} i).inv ≫ f ≫ rr) hv
    have hd : d = (2 : ℕ) • 𝟙 _ := targetDouble_row_component r (i + n - r)
    have hb : (sourceIso.{w} i).inv ≫ z ≫ p ≫ rr = scalar.{w} k := by
      simpa only [rr, Category.assoc, writeR_readR, Category.comp_id,
        Iso.inv_hom_id_assoc] using
          congrArg (fun f : (source.{w} i).X i ⟶ (physicalRow K.{w} r).X (i + n - r) =>
            (sourceIso.{w} i).inv ≫ f ≫ rr) hr
    simpa only [sourceTriple_component, hd, Category.assoc, Preadditive.comp_nsmul,
      Preadditive.nsmul_comp, Category.id_comp, Category.comp_id,
      smul_smul, show (2 : ℕ) * 3 = 6 by decide, hb] using hs
  have he := congrArg (fun f : N.{w} ⟶ N.{w} => (f.hom (ULift.up 1)).down) hm
  have hv : totalRead.{w} i n r
      (mapLinear (sourceTriple.{w} i) (physicalProductTotalMap targetDouble.{w}) n (raw.{w} i n r k)) =
        (((6 : ℕ) • scalar.{w} k).hom (ULift.up 1)).down := by
    simpa only [totalRead.{w}, p, rr, ModuleCat.hom_comp, LinearMap.comp_apply] using he
  calc
    totalRead.{w} i n r
        (mapLinear (sourceTriple.{w} i) (physicalProductTotalMap targetDouble.{w}) n (raw.{w} i n r k)) =
          (((6 : ℕ) • scalar.{w} k).hom (ULift.up 1)).down := hv
    _ = 6 * ((scalar.{w} k).hom (ULift.up 1)).down := nsmul_hom_down 6 (scalar.{w} k) (ULift.up 1)
    _ = 6 * k := congrArg (fun x : ℤ => 6 * x) ((scalar_apply k (ULift.up 1)).trans (mul_one k))

example : outputRead (0 : ℤ) 1 1
    ((rowHomProductMap (sourceTriple 0) targetDouble).f 1 |>.hom
      ((homProductTotalIso K.{0} (source 0)).hom.f 1 |>.hom (raw 0 1 1 1))) = 6 := by
  have h := homProductTotalIso_naturality (sourceTriple 0) targetDouble
  have hn := congrArg (fun f => f.f 1) h
  have hz := congrArg (fun f => f.hom (raw 0 1 1 1)) hn
  have hz' := congrArg (outputRead 0 1 1) hz
  simp only [HomologicalComplex.comp_f, AddCommGrpCat.hom_comp, AddMonoidHom.comp_apply,
    CochainComplex.HomComplex.map_f, AddCommGrpCat.hom_ofHom,
    LinearMap.toAddMonoidHom_coe] at hz'
  rw [← hz']
  rw [forward_read, coefficient_input_read]
  norm_num

example : ∀ q : ℤ, IsZero (((K.{1}.X q).X (-1)).unop) := by
  intro q
  exact negative_resolution q (-1) (by norm_num)

end MathlibExtTest.HomProductTotalInteger
