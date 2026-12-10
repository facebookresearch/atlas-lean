/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.UnboundedDiskCochainComplex
public import MathlibExt.Algebra.Homology.CochainComplex.PairCoefficientBicomplex
public import MathlibExt.Algebra.Homology.FiniteBranchSequentialCycleObstruction
public import MathlibExt.Algebra.Homology.ResolutionProductTailZeroCut
public import MathlibExt.Algebra.Homology.ResolutionProductDegreeDifferential
public import Mathlib.Tactic.Abel

/-!
# Actual product coordinates of the shared-root disk complex

The original native disk source and alternating coefficient differential
give a nonnegative-resolution bicomplex. Its actual chosen zero tail is
the original product total. The low and high diagonal cells are the
original finite-branch space, through native extension and disk charts;
the first high cell is zero. The product fans below are proved limiting
from the original chosen-total fan, not supplied as replacement models.

These are concrete coefficient-bicomplex calculations. A CE realization
and a native infinity comparison remain separate obligations.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex

universe u

namespace LinearMap.FiniteBranchBackwardLifts

variable (k : Type u) [Field k]

abbrev branchGroup : Ab.{u} := AddCommGrpCat.of (Space k)

abbrev branchModule : ModuleCat.{u} k := ModuleCat.of k (Space k)

/-- The actual unbounded native disk source with the original branch step. -/
def branchDiskSource : CochainComplex (CochainComplex (ModuleCat.{u} k) ℕ) ℤ :=
  HomologicalComplex.unboundedDiskCochainComplex (branchModule k) (ModuleCat.ofHom (step k))

/-- The actual alternating coefficient bicomplex on the original product grid. -/
def branchProductBicomplex : HomologicalComplex₂ Ab.{u}ᵒᵖ (.down ℤ) (.down ℤ) :=
  CochainComplex.alternatingProductBicomplex (branchDiskSource k)

instance branchProductBicomplex_hasTotal : (branchProductBicomplex k).HasTotal (.down ℤ) := by
  infer_instance

/-- Negative resolution cells are zero by the actual native extension. -/
theorem branchProductBicomplex_negative (q r : ℤ) (hr : r < 0) :
    IsZero (((branchProductBicomplex k).X q).X r) :=
  CochainComplex.alternatingProductBicomplex_vanishes_negative (branchDiskSource k) q r hr

/-- The original zero tail is the same actual chosen product total. -/
def branchProductZeroTailIso :
    (branchProductBicomplex k).dualResolutionTail 0 ≅
      (branchProductBicomplex k).dualResolutionTotal :=
  (branchProductBicomplex k).dualResolutionTailZeroIso (branchProductBicomplex_negative k)

/-- The actual low cell in every nonnegative resolution degree. -/
def branchProductLowCellIso (n : ℕ) :
    unop (((branchProductBicomplex k).X (-(n : ℤ))).X (n : ℤ)) ≅ branchGroup k :=
  CochainComplex.alternatingProductCellNatIso (branchDiskSource k) (-(n : ℤ)) n ≪≫
    (forget₂ (ModuleCat.{u} k) Ab.{u}).mapIso
      (HomologicalComplex.unboundedDiskLowCellIso (branchModule k) (ModuleCat.ofHom (step k)) n)

/-- The actual high cell in the next nonnegative resolution degree. -/
def branchProductHighCellIso (n : ℕ) :
    unop (((branchProductBicomplex k).X (-(n : ℤ))).X ((n + 1 : ℕ) : ℤ)) ≅ branchGroup k :=
  CochainComplex.alternatingProductCellNatIso (branchDiskSource k) (-(n : ℤ)) (n + 1) ≪≫
    (forget₂ (ModuleCat.{u} k) Ab.{u}).mapIso
      (HomologicalComplex.unboundedDiskHighCellIso (branchModule k) (ModuleCat.ofHom (step k)) n)

/-- The actual outer coefficient differential is the original branch
step under the original low and high cell charts. -/
@[reassoc]
theorem branchProductCell_outer_d (n : ℕ) :
    (branchProductLowCellIso k (n + 1)).inv ≫
        (((branchProductBicomplex k).d (-(n : ℤ)) (-((n + 1 : ℕ) : ℤ))).
          f ((n + 1 : ℕ) : ℤ)).unop ≫ (branchProductHighCellIso k n).hom =
      AddCommGrpCat.ofHom (step k).toAddMonoidHom := by
  simp only [branchProductLowCellIso, branchProductHighCellIso,
    Iso.trans_inv, Iso.trans_hom, Category.assoc]
  rw [CochainComplex.alternatingProductCellNatIso_outer_d_assoc]
  simp only [CategoryTheory.Functor.mapIso_inv, CategoryTheory.Functor.mapIso_hom]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    HomologicalComplex.unboundedDiskLowCellIso_outer_d_high]
  rfl

/-- The actual inner coefficient differential is the original identity
with its earned alternating resolution phase. -/
@[reassoc]
theorem branchProductCell_inner_d (n : ℕ) :
    (branchProductLowCellIso k n).inv ≫
        (((branchProductBicomplex k).X (-(n : ℤ))).d ((n + 1 : ℕ) : ℤ) (n : ℤ)).unop ≫
        (branchProductHighCellIso k n).hom =
      ((n + 1 : ℕ) : ℤ).negOnePow • 𝟙 (branchGroup k) := by
  simp only [branchProductLowCellIso, branchProductHighCellIso,
    Iso.trans_inv, Iso.trans_hom, Category.assoc]
  rw [CochainComplex.alternatingProductCellNatIso_inner_d_assoc,
    Linear.units_smul_comp, Linear.comp_units_smul]
  simp only [CategoryTheory.Functor.mapIso_inv, CategoryTheory.Functor.mapIso_hom]
  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    HomologicalComplex.unboundedDiskLowCellIso_d_high, CategoryTheory.Functor.map_id]

/-- The native product-total sign combines with the actual alternating
inner phase to give the negative original identity. -/
@[reassoc]
theorem branchProductCell_signed_inner_d (n : ℕ) :
    (branchProductLowCellIso k n).inv ≫
        ((-(n : ℤ)).negOnePow •
          (((branchProductBicomplex k).X (-(n : ℤ))).d ((n + 1 : ℕ) : ℤ) (n : ℤ)).unop) ≫
        (branchProductHighCellIso k n).hom = -𝟙 (branchGroup k) := by
  rw [Linear.units_smul_comp, Linear.comp_units_smul, branchProductCell_inner_d, smul_smul]
  have hphase : (-(n : ℤ)).negOnePow * ((n + 1 : ℕ) : ℤ).negOnePow = (-1 : ℤˣ) := by
    rw [← Int.negOnePow_add]
    have hn : -(n : ℤ) + ((n + 1 : ℕ) : ℤ) = 1 := by omega
    rw [hn]
    norm_num
  rw [hphase, Units.neg_smul, one_smul]

private def lowFanCellIso (n : ℕ) :
    (branchProductBicomplex k).dualResolutionTailDegreeRowFamily 0 0 n ≅ branchGroup k :=
  eqToIso (by
    change unop (((branchProductBicomplex k).X (0 - (0 + (n : ℤ)))).X (0 + (n : ℤ))) =
      unop (((branchProductBicomplex k).X (-(n : ℤ))).X (n : ℤ))
    rw [zero_add, zero_sub]) ≪≫ branchProductLowCellIso k n

private def highFanCellIso (n : ℕ) :
    (branchProductBicomplex k).dualResolutionTailDegreeRowFamily 0 1 (n + 1) ≅ branchGroup k :=
  eqToIso (by
    have hq : 1 - (0 + ((n + 1 : ℕ) : ℤ)) = -(n : ℤ) := by omega
    change unop (((branchProductBicomplex k).X (1 - (0 + ((n + 1 : ℕ) : ℤ)))).
      X (0 + ((n + 1 : ℕ) : ℤ))) =
      unop (((branchProductBicomplex k).X (-(n : ℤ))).X ((n + 1 : ℕ) : ℤ))
    rw [hq, zero_add]) ≪≫ branchProductHighCellIso k n

private theorem firstHighCell_isZero :
    IsZero ((branchProductBicomplex k).dualResolutionTailDegreeRowFamily 0 1 0) := by
  have hz := HomologicalComplex.unboundedDiskCochainComplex_component_isZero_positive
    (branchModule k) (ModuleCat.ofHom (step k)) 1 0 (by omega)
  have hid := congrArg (fun f => (forget₂ (ModuleCat.{u} k) Ab.{u}).map f)
    ((IsZero.iff_id_eq_zero _).mp hz)
  have hf : IsZero ((forget₂ (ModuleCat.{u} k) Ab.{u}).obj (((branchDiskSource k).X 1).X 0)) :=
    (IsZero.iff_id_eq_zero _).mpr (by
      simpa only [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero] using hid)
  exact hf.of_iso (CochainComplex.alternatingProductCellNatIso (branchDiskSource k) 1 0)

/-- The actual first high cell is zero in the original coefficient grid. -/
theorem branchProductFirstHighCell_isZero :
    IsZero (unop (((branchProductBicomplex k).X 1).X 0)) := firstHighCell_isZero k

/-- The original low-degree product fan, through the actual native cell charts. -/
def branchLowFan : Fan (fun _ : ℕ => branchGroup k) :=
  Fan.mk (((branchProductBicomplex k).dualResolutionTail 0).X 0) (fun n =>
    (branchProductBicomplex k).dualResolutionTailDegreeProjection 0 (-(n : ℤ)) (n : ℤ) 0
      (by omega) ≫ (branchProductLowCellIso k n).hom)

/-- The low fan is limiting by the original actual-total fan and its
zero below-cutoff projections. -/
def branchLowFanIsLimit : IsLimit (branchLowFan k) := by
  let hc := (branchProductBicomplex k).dualResolutionTailDegreeFanIsLimit 0 0
  let lift (s : Fan (fun _ : ℕ => branchGroup k)) :
      s.pt ⟶ ((branchProductBicomplex k).dualResolutionTail 0).X 0 :=
    Fan.IsLimit.lift hc (fun n => s.proj n ≫ (lowFanCellIso k n).inv)
  have hprojection (s : Fan (fun _ : ℕ => branchGroup k)) (n : ℕ) :
      lift s ≫ (branchProductBicomplex k).dualResolutionTailDegreeProjection
          0 (-(n : ℤ)) (n : ℤ) 0 (by omega) =
        s.proj n ≫ (branchProductLowCellIso k n).inv := by
    simpa only [lift, HomologicalComplex₂.dualResolutionTailDegreeFan, Fan.mk_π_app,
      lowFanCellIso, HomologicalComplex₂.dualResolutionTailDegreeRowFamily,
      zero_add, zero_sub, eqToIso_refl, Iso.trans_inv, Iso.refl_inv, Category.comp_id] using
      Fan.IsLimit.fac hc (fun n => s.proj n ≫ (lowFanCellIso k n).inv) n
  have hfac (s : Fan (fun _ : ℕ => branchGroup k)) (n : ℕ) :
      lift s ≫ (branchLowFan k).proj n = s.proj n := by
    change lift s ≫
      ((branchProductBicomplex k).dualResolutionTailDegreeProjection
        0 (-(n : ℤ)) (n : ℤ) 0 (by omega) ≫ (branchProductLowCellIso k n).hom) = s.proj n
    rw [← Category.assoc, hprojection, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine Fan.IsLimit.mk (branchLowFan k) lift hfac ?_
  intro s m hm
  apply (branchProductBicomplex k).dualResolutionTailDegree_hom_ext 0 0
  intro q r hqr
  by_cases hr : 0 ≤ r
  · obtain ⟨n, hn⟩ := Int.le.dest hr
    obtain rfl : r = (n : ℤ) := by omega
    obtain rfl : q = -(n : ℤ) := by omega
    apply (cancel_mono (branchProductLowCellIso k n).hom).mp
    rw [Category.assoc, Category.assoc]
    exact (hm n).trans (hfac s n).symm
  · rw [HomologicalComplex₂.dualResolutionTailDegreeProjection_eq_zero _ _ _ _ _ _ (by omega),
      comp_zero, comp_zero]

/-- The original high-degree product fan; its first zero cell is
excluded by its proved zero-object property. -/
def branchHighFan : Fan (fun _ : ℕ => branchGroup k) :=
  Fan.mk (((branchProductBicomplex k).dualResolutionTail 0).X 1) (fun n =>
    (branchProductBicomplex k).dualResolutionTailDegreeProjection 0 (-(n : ℤ))
      ((n + 1 : ℕ) : ℤ) 1 (by omega) ≫ (branchProductHighCellIso k n).hom)

/-- The high fan is limiting by the original actual-total fan,
including the earned first zero cell and below-cutoff projections. -/
def branchHighFanIsLimit : IsLimit (branchHighFan k) := by
  let hc := (branchProductBicomplex k).dualResolutionTailDegreeFanIsLimit 0 1
  let legs (s : Fan (fun _ : ℕ => branchGroup k)) :
      ∀ m : ℕ, s.pt ⟶ (branchProductBicomplex k).dualResolutionTailDegreeRowFamily 0 1 m
    | 0 => 0
    | n + 1 => s.proj n ≫ (highFanCellIso k n).inv
  let lift (s : Fan (fun _ : ℕ => branchGroup k)) :
      s.pt ⟶ ((branchProductBicomplex k).dualResolutionTail 0).X 1 :=
    Fan.IsLimit.lift hc (legs s)
  have hprojection (s : Fan (fun _ : ℕ => branchGroup k)) (n : ℕ) :
      lift s ≫ (branchProductBicomplex k).dualResolutionTailDegreeProjection
          0 (-(n : ℤ)) ((n + 1 : ℕ) : ℤ) 1 (by omega) =
        s.proj n ≫ (branchProductHighCellIso k n).inv := by
    have hq : 1 - (0 + ((n + 1 : ℕ) : ℤ)) = -(n : ℤ) := by omega
    simpa only [lift, legs, HomologicalComplex₂.dualResolutionTailDegreeFan, Fan.mk_π_app,
      highFanCellIso, HomologicalComplex₂.dualResolutionTailDegreeRowFamily,
      hq, zero_add, eqToIso_refl, Iso.trans_inv, Iso.refl_inv, Category.comp_id] using
      Fan.IsLimit.fac hc (legs s) (n + 1)
  have hfac (s : Fan (fun _ : ℕ => branchGroup k)) (n : ℕ) :
      lift s ≫ (branchHighFan k).proj n = s.proj n := by
    change lift s ≫
      ((branchProductBicomplex k).dualResolutionTailDegreeProjection
        0 (-(n : ℤ)) ((n + 1 : ℕ) : ℤ) 1 (by omega) ≫
          (branchProductHighCellIso k n).hom) = s.proj n
    rw [← Category.assoc, hprojection, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine Fan.IsLimit.mk (branchHighFan k) lift hfac ?_
  intro s m hm
  apply (branchProductBicomplex k).dualResolutionTailDegree_hom_ext 0 1
  intro q r hqr
  by_cases hr : r < 0
  · rw [HomologicalComplex₂.dualResolutionTailDegreeProjection_eq_zero _ _ _ _ _ _ hr,
      comp_zero, comp_zero]
  · by_cases hr₀ : r = 0
    · subst r
      obtain rfl : q = 1 := by omega
      exact (firstHighCell_isZero k).eq_of_tgt _ _
    · obtain ⟨n, hn⟩ := Int.le.dest (show 1 ≤ r by omega)
      obtain rfl : r = ((n + 1 : ℕ) : ℤ) := by omega
      obtain rfl : q = -(n : ℤ) := by omega
      apply (cancel_mono (branchProductHighCellIso k n).hom).mp
      rw [Category.assoc, Category.assoc]
      exact (hm n).trans (hfac s n).symm

/-- The original chosen low total degree has its actual sequential
product coordinates, by the two proved limit fans. -/
def branchLowTotalIso : ((branchProductBicomplex k).dualResolutionTail 0).X 0 ≅
    sequentialProduct (branchTower k) where
  hom := Fan.IsLimit.lift (productIsProduct (fun n : ℕ => (branchTower k).obj (op n)))
    (fun n => (branchLowFan k).proj n)
  inv := Fan.IsLimit.lift (branchLowFanIsLimit k) (branchTowerProjection k)
  hom_inv_id := by
    apply Fan.IsLimit.hom_ext (branchLowFanIsLimit k)
    intro n
    simp only [Category.assoc, Fan.IsLimit.fac, Fan.IsLimit.fac_assoc, Category.id_comp]
  inv_hom_id := by
    apply Pi.hom_ext
    intro n
    simp only [Category.assoc, Fan.IsLimit.fac, Fan.IsLimit.fac_assoc, Category.id_comp]

/-- The original chosen high total degree has its actual sequential
product coordinates, by the two proved limit fans. -/
def branchHighTotalIso : ((branchProductBicomplex k).dualResolutionTail 0).X 1 ≅
    sequentialProduct (branchTower k) where
  hom := Fan.IsLimit.lift (productIsProduct (fun n : ℕ => (branchTower k).obj (op n)))
    (fun n => (branchHighFan k).proj n)
  inv := Fan.IsLimit.lift (branchHighFanIsLimit k) (branchTowerProjection k)
  hom_inv_id := by
    apply Fan.IsLimit.hom_ext (branchHighFanIsLimit k)
    intro n
    simp only [Category.assoc, Fan.IsLimit.fac, Fan.IsLimit.fac_assoc, Category.id_comp]
  inv_hom_id := by
    apply Pi.hom_ext
    intro n
    simp only [Category.assoc, Fan.IsLimit.fac, Fan.IsLimit.fac_assoc, Category.id_comp]

/-- The low comparison keeps every original native diagonal projection. -/
@[reassoc]
theorem branchLowTotalIso_hom_projection (n : ℕ) :
    (branchLowTotalIso k).hom ≫ branchTowerProjection k n =
      (branchProductBicomplex k).dualResolutionTailDegreeProjection
        0 (-(n : ℤ)) (n : ℤ) 0 (by omega) ≫ (branchProductLowCellIso k n).hom :=
  Fan.IsLimit.fac (productIsProduct (fun n : ℕ => (branchTower k).obj (op n)))
    (fun n => (branchLowFan k).proj n) n

/-- Its inverse keeps every original native low diagonal projection. -/
@[reassoc]
theorem branchLowTotalIso_inv_projection (n : ℕ) :
    (branchLowTotalIso k).inv ≫ (branchProductBicomplex k).dualResolutionTailDegreeProjection
        0 (-(n : ℤ)) (n : ℤ) 0 (by omega) =
      branchTowerProjection k n ≫ (branchProductLowCellIso k n).inv := by
  apply (cancel_mono (branchProductLowCellIso k n).hom).mp
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact Fan.IsLimit.fac (branchLowFanIsLimit k) (branchTowerProjection k) n

/-- The high comparison keeps every original positive-resolution
diagonal projection. -/
@[reassoc]
theorem branchHighTotalIso_hom_projection (n : ℕ) :
    (branchHighTotalIso k).hom ≫ branchTowerProjection k n =
      (branchProductBicomplex k).dualResolutionTailDegreeProjection
        0 (-(n : ℤ)) ((n + 1 : ℕ) : ℤ) 1 (by omega) ≫ (branchProductHighCellIso k n).hom :=
  Fan.IsLimit.fac (productIsProduct (fun n : ℕ => (branchTower k).obj (op n)))
    (fun n => (branchHighFan k).proj n) n

/-- Its inverse keeps every original native high diagonal projection. -/
@[reassoc]
theorem branchHighTotalIso_inv_projection (n : ℕ) :
    (branchHighTotalIso k).inv ≫ (branchProductBicomplex k).dualResolutionTailDegreeProjection
        0 (-(n : ℤ)) ((n + 1 : ℕ) : ℤ) 1 (by omega) =
      branchTowerProjection k n ≫ (branchProductHighCellIso k n).inv := by
  apply (cancel_mono (branchProductHighCellIso k n).hom).mp
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact Fan.IsLimit.fac (branchHighFanIsLimit k) (branchTowerProjection k) n

/-- The actual chosen product-total differential is the negative
original native sequential difference under the constructed low/high
coordinate isomorphisms. Both maps and both signs are retained. -/
theorem branchProductDifferential_eq_neg_sequentialDifference :
    (branchLowTotalIso k).inv ≫ ((branchProductBicomplex k).dualResolutionTail 0).d 0 1 ≫
        (branchHighTotalIso k).hom = -sequentialDifference (branchTower k) := by
  apply Pi.hom_ext
  intro n
  let low (j : ℕ) := (branchProductBicomplex k).dualResolutionTailDegreeProjection
    0 (-(j : ℤ)) (j : ℤ) 0 (by omega)
  let high := (branchProductBicomplex k).dualResolutionTailDegreeProjection
    0 (-(n : ℤ)) ((n + 1 : ℕ) : ℤ) 1 (by omega)
  let v := (((branchProductBicomplex k).d (-(n : ℤ)) (-((n + 1 : ℕ) : ℤ))).
    f ((n + 1 : ℕ) : ℤ)).unop
  let h := (((branchProductBicomplex k).X (-(n : ℤ))).
    d ((n + 1 : ℕ) : ℤ) (n : ℤ)).unop
  have hd : ((branchProductBicomplex k).dualResolutionTail 0).d 0 1 ≫ high =
      low (n + 1) ≫ v + (-(n : ℤ)).negOnePow • (low n ≫ h) := by
    have hq : -(n : ℤ) - 1 = -((n + 1 : ℕ) : ℤ) := by omega
    have hr : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
    simpa only [zero_add, hq, hr] using
      (branchProductBicomplex k).dualResolutionTailDegreeProjection_d
        0 (-(n : ℤ)) ((n + 1 : ℕ) : ℤ) 0 (by omega)
  have ha : (branchLowTotalIso k).inv ≫ (low (n + 1) ≫ v) ≫
      (branchProductHighCellIso k n).hom =
      branchTowerProjection k (n + 1) ≫ AddCommGrpCat.ofHom (step k).toAddMonoidHom := by
    simp only [Category.assoc]
    rw [branchLowTotalIso_inv_projection_assoc, branchProductCell_outer_d]
  have hb : (branchLowTotalIso k).inv ≫ ((-(n : ℤ)).negOnePow • (low n ≫ h)) ≫
      (branchProductHighCellIso k n).hom = -branchTowerProjection k n := by
    rw [← Linear.comp_units_smul]
    simp only [Category.assoc]
    rw [branchLowTotalIso_inv_projection_assoc, branchProductCell_signed_inner_d,
      Preadditive.comp_neg, Category.comp_id]
  calc
    _ = (branchLowTotalIso k).inv ≫
        (((branchProductBicomplex k).dualResolutionTail 0).d 0 1 ≫ high) ≫
          (branchProductHighCellIso k n).hom := by
      simp only [Category.assoc, branchHighTotalIso_hom_projection]
    _ = (branchLowTotalIso k).inv ≫
        (low (n + 1) ≫ v + (-(n : ℤ)).negOnePow • (low n ≫ h)) ≫
          (branchProductHighCellIso k n).hom := by rw [hd]
    _ = branchTowerProjection k (n + 1) ≫ AddCommGrpCat.ofHom (step k).toAddMonoidHom -
        branchTowerProjection k n := by
      rw [Preadditive.add_comp, Preadditive.comp_add, ha, hb]
      rfl
    _ = (-sequentialDifference (branchTower k)) ≫ branchTowerProjection k n := by
      rw [Preadditive.neg_comp, branchTower_difference_projection]
      abel

/-- The original actual differential factors through the native
sequential difference by the same constructed coordinate maps. -/
theorem branchProductDifferential_factor :
    ((branchProductBicomplex k).dualResolutionTail 0).d 0 1 ≫ (branchHighTotalIso k).hom =
      (branchLowTotalIso k).hom ≫ -sequentialDifference (branchTower k) := by
  apply (cancel_epi (branchLowTotalIso k).inv).mp
  rw [← Category.assoc, branchProductDifferential_eq_neg_sequentialDifference,
    Iso.inv_hom_id_assoc]

/-- The actual product-total differential is monic, because its
negative sequential-difference factor is injective. -/
theorem branchProductDifferential_mono :
    Mono (((branchProductBicomplex k).dualResolutionTail 0).d 0 1) := by
  have hneg : Mono (-sequentialDifference (branchTower k)) :=
    (AddCommGrpCat.mono_iff_injective _).mpr (by
      intro x y hxy
      change -(sequentialDifference (branchTower k) x) =
        -(sequentialDifference (branchTower k) y) at hxy
      exact branchTower_difference_injective k (neg_injective hxy))
  letI := hneg
  have hd : Mono (((branchProductBicomplex k).dualResolutionTail 0).d 0 1 ≫
      (branchHighTotalIso k).hom) := by
    rw [branchProductDifferential_factor]
    infer_instance
  letI := hd
  exact mono_of_mono_fac (rfl :
    ((branchProductBicomplex k).dualResolutionTail 0).d 0 1 ≫ (branchHighTotalIso k).hom =
      ((branchProductBicomplex k).dualResolutionTail 0).d 0 1 ≫ (branchHighTotalIso k).hom)

/-- Zeroth cohomology of the actual chosen zero tail is zero, using
the original monic differential and native homology short complex. -/
theorem branchProductZeroTail_homology_zero_isZero :
    IsZero (((branchProductBicomplex k).dualResolutionTail 0).homology 0) := by
  let T := ((branchProductBicomplex k).dualResolutionTail 0).sc' (-1) 0 1
  letI : Mono T.g := branchProductDifferential_mono k
  have hf : T.f = 0 := by
    apply (cancel_mono T.g).mp
    rw [T.zero, zero_comp]
  have hT : T.Exact := (T.exact_iff_mono hf).mpr inferInstance
  have hz := (ShortComplex.exact_iff_isZero_homology T).mp hT
  exact hz.of_iso
    (((branchProductBicomplex k).dualResolutionTail 0).homologyIsoSc' (-1) 0 1
      (CochainComplex.prev ℤ 0) (CochainComplex.next ℤ 0))

/-- The same zeroth-cohomology vanishing belongs to the original
chosen product total through the actual zero-tail inclusion isomorphism. -/
theorem branchProductTotal_homology_zero_isZero :
    IsZero ((branchProductBicomplex k).dualResolutionTotal.homology 0) :=
  (branchProductZeroTail_homology_zero_isZero k).of_iso
    ((HomologicalComplex.homologyFunctor Ab.{u} (.up ℤ) 0).mapIso
      (branchProductZeroTailIso k)).symm

end LinearMap.FiniteBranchBackwardLifts
