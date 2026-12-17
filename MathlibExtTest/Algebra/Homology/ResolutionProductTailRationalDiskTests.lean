/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.ResolutionProductTailWindowHomotopy
import Mathlib.Algebra.Homology.Double
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Algebra.Category.ModuleCat.Limits
meta import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Adjacent resolution windows of a rational disk

The bicomplex has horizontal degree zero and the identity of `ℚ` in
resolution degrees one and zero. Its native contraction, signed totalization
and opposite give an operator from the physical window `[1,2)` to `[0,1)`.
The degree-one-to-zero operator and the first-layer connecting map are
detected on the rational unit through the original product coordinates.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂ Opposite

namespace ResolutionProductTailRationalDiskTests

noncomputable section

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q : C := ModuleCat.of ℚ ℚ
private abbrev down := ComplexShape.down ℤ
private abbrev up := ComplexShape.up ℤ

private abbrev horizontalPoint : ChainComplex Cᵒᵖ ℤ :=
  (HomologicalComplex.single Cᵒᵖ down (0 : ℤ)).obj (op Q)

private lemma resolutionRel : down.Rel (1 : ℤ) 0 := by
  change (0 : ℤ) + 1 = 1
  norm_num

private abbrev resolutionDisk : ChainComplex (ChainComplex Cᵒᵖ ℤ) ℤ :=
  HomologicalComplex.double (𝟙 horizontalPoint) resolutionRel

private abbrev K : HomologicalComplex₂ Cᵒᵖ down down := resolutionDisk.flip

private def resolutionOneIso : resolutionDisk.X 1 ≅ horizontalPoint :=
  HomologicalComplex.doubleXIso₀ (𝟙 horizontalPoint) resolutionRel

private def resolutionZeroIso : resolutionDisk.X 0 ≅ horizontalPoint :=
  HomologicalComplex.doubleXIso₁ (𝟙 horizontalPoint) resolutionRel (by norm_num)

private def rawContraction (i j : ℤ) : resolutionDisk.X i ⟶ resolutionDisk.X j :=
  if hi : i = 0 then
    if hj : j = 1 then
      (resolutionDisk.XIsoOfEq hi).hom ≫ resolutionZeroIso.hom ≫
        resolutionOneIso.inv ≫ (resolutionDisk.XIsoOfEq hj).inv
    else 0
  else 0

private lemma rawContraction_zero (i j : ℤ) (hij : ¬ down.Rel j i) :
    rawContraction i j = 0 := by
  by_cases hi : i = 0
  · by_cases hj : j = 1
    · subst i
      subst j
      exact False.elim (hij resolutionRel)
    · simp only [rawContraction, dif_pos hi, dif_neg hj]
  · simp only [rawContraction, dif_neg hi]

private lemma rawContraction_zero_one :
    rawContraction 0 1 = resolutionZeroIso.hom ≫ resolutionOneIso.inv := by
  simp [rawContraction]

private lemma disk_d_one_zero :
    resolutionDisk.d 1 0 = resolutionOneIso.hom ≫ resolutionZeroIso.inv := by
  simpa only [resolutionOneIso, resolutionZeroIso, Category.id_comp] using
    HomologicalComplex.double_d (𝟙 horizontalPoint) resolutionRel (by norm_num)

private lemma rawContraction_boundary :
    HomologicalComplex.nullHomotopicMap rawContraction = 𝟙 resolutionDisk := by
  apply HomologicalComplex.from_double_hom_ext
  · rw [HomologicalComplex.nullHomotopicMap_f
      (k₂ := (2 : ℤ)) (k₁ := (1 : ℤ)) (k₀ := (0 : ℤ))
      (by change (1 : ℤ) + 1 = 2; norm_num) resolutionRel]
    simp only [rawContraction_zero_one, rawContraction, dif_neg (by norm_num : (1 : ℤ) ≠ 0),
      zero_comp, add_zero, HomologicalComplex.id_f]
    rw [disk_d_one_zero]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
  · rw [HomologicalComplex.nullHomotopicMap_f
      (k₂ := (1 : ℤ)) (k₁ := (0 : ℤ)) (k₀ := (-1 : ℤ)) resolutionRel
      (by change (-1 : ℤ) + 1 = 0; norm_num)]
    rw [HomologicalComplex.double_d_eq_zero₀ (𝟙 horizontalPoint) resolutionRel
      0 (-1) (by norm_num), zero_comp, zero_add, rawContraction_zero_one,
      disk_d_one_zero]
    simp only [HomologicalComplex.id_f, Category.assoc,
      Iso.inv_hom_id_assoc, Iso.hom_inv_id]

private def diskContraction : Homotopy (𝟙 resolutionDisk) 0 :=
  (Homotopy.ofEq rawContraction_boundary.symm).trans
    (HomologicalComplex.nullHomotopy rawContraction rawContraction_zero)

private def doubleFlipIso : K.flip ≅ resolutionDisk :=
  ((HomologicalComplex₂.flipEquivalenceUnitIso Cᵒᵖ down down).app resolutionDisk).symm

private def nativeFlipContraction :
    Homotopy (flipMap (𝟙 K)) (flipMap (0 : K ⟶ K)) := by
  let h := (diskContraction.compLeft doubleFlipIso.hom).compRight doubleFlipIso.inv
  refine (Homotopy.ofEq ?_).trans (h.trans (Homotopy.ofEq ?_))
  · change 𝟙 K.flip = doubleFlipIso.hom ≫ 𝟙 resolutionDisk ≫ doubleFlipIso.inv
    simp only [Category.id_comp, Iso.hom_inv_id]
  · change doubleFlipIso.hom ≫ (0 : resolutionDisk ⟶ resolutionDisk) ≫
      doubleFlipIso.inv = 0
    simp only [comp_zero, zero_comp]

private def cellZeroIso : Opposite.unop ((K.X 0).X 0) ≅ Q :=
  ((HomologicalComplex.eval Cᵒᵖ down (0 : ℤ)).mapIso resolutionZeroIso ≪≫
    HomologicalComplex.singleObjXSelf down (0 : ℤ) (op Q)).unop

private def cellOneIso : Opposite.unop ((K.X 0).X 1) ≅ Q :=
  ((HomologicalComplex.eval Cᵒᵖ down (0 : ℤ)).mapIso resolutionOneIso ≪≫
    HomologicalComplex.singleObjXSelf down (0 : ℤ) (op Q)).unop

private lemma cell_isZero_of_horizontal (q r : ℤ) (hq : q ≠ 0) :
    IsZero (Opposite.unop ((K.X q).X r)) := by
  have hq0 : IsZero (horizontalPoint.X q) :=
    HomologicalComplex.isZero_single_obj_X down (0 : ℤ) (op Q) q hq
  change IsZero (Opposite.unop ((resolutionDisk.X r).X q))
  by_cases hr : r = 1
  · subst r
    exact (hq0.of_iso
      ((HomologicalComplex.eval Cᵒᵖ down q).mapIso resolutionOneIso)).unop
  · by_cases hr0 : r = 0
    · subst r
      exact (hq0.of_iso
        ((HomologicalComplex.eval Cᵒᵖ down q).mapIso resolutionZeroIso)).unop
    · exact ((HomologicalComplex.eval Cᵒᵖ down q).map_isZero
        (HomologicalComplex.isZero_double_X (𝟙 horizontalPoint) resolutionRel r hr hr0)).unop

private lemma cell_isZero_of_resolution (q r : ℤ) (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    IsZero (Opposite.unop ((K.X q).X r)) := by
  change IsZero (Opposite.unop ((resolutionDisk.X r).X q))
  exact ((HomologicalComplex.eval Cᵒᵖ down q).map_isZero
    (HomologicalComplex.isZero_double_X (𝟙 horizontalPoint) resolutionRel r hr1 hr0)).unop

private def cellUnit (q r : ℤ) : Q ⟶ Opposite.unop ((K.X q).X r) :=
  if h : q = 0 ∧ r = 0 then
    cellZeroIso.inv ≫ (K.XXIsoOfEq h.1.symm h.2.symm).unop.hom
  else if h : q = 0 ∧ r = 1 then
    cellOneIso.inv ≫ (K.XXIsoOfEq h.1.symm h.2.symm).unop.hom
  else 0

private lemma cellUnit_zero_zero : cellUnit 0 0 = cellZeroIso.inv := by
  simp [cellUnit]

private lemma cellUnit_zero_one : cellUnit 0 1 = cellOneIso.inv := by
  simp [cellUnit]

private def tailUnit (p n : ℤ) : Q ⟶ (K.dualResolutionTail p).X n :=
  (K.dualResolutionTailDegreeFanIsLimit p n).lift
    (Fan.mk Q (fun m : ℕ => cellUnit (n - (p + (m : ℤ))) (p + (m : ℤ))))

private lemma tailUnit_projection (p n : ℤ) (m : ℕ) :
    tailUnit p n ≫
        K.dualResolutionTailDegreeProjection
          p (n - (p + (m : ℤ))) (p + (m : ℤ)) n (by omega) =
      cellUnit (n - (p + (m : ℤ))) (p + (m : ℤ)) :=
  (K.dualResolutionTailDegreeFanIsLimit p n).fac _ (Discrete.mk m)

private abbrev tailZeroReader : (K.dualResolutionTail 0).X 0 ⟶ Q :=
  K.dualResolutionTailDegreeProjection 0 0 0 0 (by norm_num) ≫ cellZeroIso.hom

private abbrev tailOneReader : (K.dualResolutionTail 1).X 1 ⟶ Q :=
  K.dualResolutionTailDegreeProjection 1 0 1 1 (by norm_num) ≫ cellOneIso.hom

private abbrev wholeDegreeOneReader : (K.dualResolutionTail 0).X 1 ⟶ Q :=
  K.dualResolutionTailDegreeProjection 0 0 1 1 (by norm_num) ≫ cellOneIso.hom

private lemma tailUnit_zero_projection :
    tailUnit 0 0 ≫ K.dualResolutionTailDegreeProjection 0 0 0 0 (by norm_num) =
      cellZeroIso.inv := by
  simpa only [Nat.cast_zero, add_zero, sub_zero, cellUnit_zero_zero] using
    tailUnit_projection 0 0 0

private lemma tailUnit_one_projection :
    tailUnit 1 1 ≫ K.dualResolutionTailDegreeProjection 1 0 1 1 (by norm_num) =
      cellOneIso.inv := by
  simpa only [Nat.cast_zero, add_zero, sub_self, cellUnit_zero_one] using
    tailUnit_projection 1 1 0

private lemma wholeUnit_one_projection :
    tailUnit 0 1 ≫ K.dualResolutionTailDegreeProjection 0 0 1 1 (by norm_num) =
      cellOneIso.inv := by
  simpa only [Nat.cast_one, zero_add, sub_self, cellUnit_zero_one] using
    tailUnit_projection 0 1 1

private lemma tailUnit_zero_reader : tailUnit 0 0 ≫ tailZeroReader = 𝟙 Q := by
  rw [← Category.assoc, tailUnit_zero_projection, Iso.inv_hom_id]

private lemma tailUnit_one_reader : tailUnit 1 1 ≫ tailOneReader = 𝟙 Q := by
  rw [← Category.assoc, tailUnit_one_projection, Iso.inv_hom_id]

private lemma wholeUnit_one_reader : tailUnit 0 1 ≫ wholeDegreeOneReader = 𝟙 Q := by
  rw [← Category.assoc, wholeUnit_one_projection, Iso.inv_hom_id]

private lemma tailZeroReader_unit :
    tailZeroReader ≫ tailUnit 0 0 = 𝟙 ((K.dualResolutionTail 0).X 0) := by
  apply K.dualResolutionTailDegree_hom_ext 0 0
  intro q r hqr
  by_cases hq : q = 0
  · subst q
    have hr : r = 0 := by omega
    subst r
    simp only [Category.assoc, tailUnit_zero_projection, tailZeroReader,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · exact (cell_isZero_of_horizontal q r hq).eq_of_tgt _ _

private lemma tailOneReader_unit :
    tailOneReader ≫ tailUnit 1 1 = 𝟙 ((K.dualResolutionTail 1).X 1) := by
  apply K.dualResolutionTailDegree_hom_ext 1 1
  intro q r hqr
  by_cases hq : q = 0
  · subst q
    have hr : r = 1 := by omega
    subst r
    simp only [Category.assoc, tailUnit_one_projection, tailOneReader,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · exact (cell_isZero_of_horizontal q r hq).eq_of_tgt _ _

private lemma wholeDegreeOneReader_unit :
    wholeDegreeOneReader ≫ tailUnit 0 1 = 𝟙 ((K.dualResolutionTail 0).X 1) := by
  apply K.dualResolutionTailDegree_hom_ext 0 1
  intro q r hqr
  by_cases hq : q = 0
  · subst q
    have hr : r = 1 := by omega
    subst r
    simp only [Category.assoc, wholeUnit_one_projection, wholeDegreeOneReader,
      Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  · exact (cell_isZero_of_horizontal q r hq).eq_of_tgt _ _

private def tailZeroIso : (K.dualResolutionTail 0).X 0 ≅ Q where
  hom := tailZeroReader
  inv := tailUnit 0 0
  hom_inv_id := tailZeroReader_unit
  inv_hom_id := tailUnit_zero_reader

private def tailOneIso : (K.dualResolutionTail 1).X 1 ≅ Q where
  hom := tailOneReader
  inv := tailUnit 1 1
  hom_inv_id := tailOneReader_unit
  inv_hom_id := tailUnit_one_reader

private def wholeDegreeOneIso : (K.dualResolutionTail 0).X 1 ≅ Q where
  hom := wholeDegreeOneReader
  inv := tailUnit 0 1
  hom_inv_id := wholeDegreeOneReader_unit
  inv_hom_id := wholeUnit_one_reader

private lemma tail_isZero_below (p n : ℤ) (hn : n < p) :
    IsZero ((K.dualResolutionTail p).X n) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply K.dualResolutionTailDegree_hom_ext p n
  intro q r hqr
  by_cases hr : r < p
  · rw [K.dualResolutionTailDegreeProjection_eq_zero p q r n hqr hr]
    simp only [comp_zero]
  · by_cases hq : q = 0
    · subst q
      omega
    · exact (cell_isZero_of_horizontal q r hq).eq_of_tgt _ _

private lemma tail_isZero_off_disk (p n : ℤ) (hn0 : n ≠ 0) (hn1 : n ≠ 1) :
    IsZero ((K.dualResolutionTail p).X n) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply K.dualResolutionTailDegree_hom_ext p n
  intro q r hqr
  by_cases hq : q = 0
  · subst q
    have hr : r = n := by omega
    subst r
    exact (cell_isZero_of_resolution 0 n hn0 hn1).eq_of_tgt _ _
  · exact (cell_isZero_of_horizontal q r hq).eq_of_tgt _ _

private abbrev tailInclusion : K.dualResolutionTail 1 ⟶ K.dualResolutionTail 0 :=
  K.dualResolutionTailMap 0 1 (by norm_num)

private abbrev tailUpperInclusion : K.dualResolutionTail 2 ⟶ K.dualResolutionTail 1 :=
  K.dualResolutionTailMap 1 2 (by norm_num)

private abbrev lowerWindow : CochainComplex C ℤ := cokernel tailInclusion
private abbrev upperWindow : CochainComplex C ℤ := cokernel tailUpperInclusion

private lemma tailInclusion_reader : tailInclusion.f 1 ≫ wholeDegreeOneReader =
    tailOneReader := by
  simpa only [Category.assoc] using
    congrArg (fun f => f ≫ cellOneIso.hom)
      (K.dualResolutionTailDegreeProjection_naturality 0 1 0 1 1
        (by norm_num) (by norm_num))

private lemma tailInclusion_unit : tailUnit 1 1 ≫ tailInclusion.f 1 = tailUnit 0 1 := by
  have : Mono wholeDegreeOneReader := by
    change Mono wholeDegreeOneIso.hom
    infer_instance
  apply (cancel_mono wholeDegreeOneReader).mp
  simp only [Category.assoc, tailInclusion_reader,
    tailUnit_one_reader, wholeUnit_one_reader]

private lemma lowerWindow_degree_one_isZero : IsZero (lowerWindow.X 1) := by
  have : Epi (tailUnit 0 1) := by
    change Epi wholeDegreeOneIso.inv
    infer_instance
  have hπ : (cokernel.π tailInclusion).f 1 = 0 := by
    apply (cancel_epi (tailUnit 0 1)).mp
    rw [← tailInclusion_unit, Category.assoc]
    have h := HomologicalComplex.congr_hom (cokernel.condition tailInclusion) 1
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f,
      comp_zero] using congrArg (fun f => tailUnit 1 1 ≫ f) h
  exact IsZero.of_epi_eq_zero ((cokernel.π tailInclusion).f 1) hπ

private lemma lowerWindow_degree_minus_one_isZero : IsZero (lowerWindow.X (-1)) :=
  IsZero.of_epi ((cokernel.π tailInclusion).f (-1))
    (tail_isZero_below 0 (-1) (by norm_num))

private def lowerTailReaderMap : K.dualResolutionTail 0 ⟶
    (HomologicalComplex.single C up (0 : ℤ)).obj Q :=
  HomologicalComplex.mkHomToSingle tailZeroReader (by
    intro i hi
    have hi' : i = -1 := by change i + 1 = 0 at hi; omega
    subst i
    exact (tail_isZero_below 0 (-1) (by norm_num)).eq_of_src _ _)

private def upperTailReaderMap : K.dualResolutionTail 1 ⟶
    (HomologicalComplex.single C up (1 : ℤ)).obj Q :=
  HomologicalComplex.mkHomToSingle tailOneReader (by
    intro i hi
    have hi' : i = 0 := by change i + 1 = 1 at hi; omega
    subst i
    exact (tail_isZero_below 1 0 (by norm_num)).eq_of_src _ _)

private lemma lowerTailReaderMap_kills : tailInclusion ≫ lowerTailReaderMap = 0 := by
  apply HomologicalComplex.to_single_hom_ext
  exact (tail_isZero_below 1 0 (by norm_num)).eq_of_src _ _

private lemma upperTailReaderMap_kills : tailUpperInclusion ≫ upperTailReaderMap = 0 := by
  apply HomologicalComplex.to_single_hom_ext
  exact (tail_isZero_below 2 1 (by norm_num)).eq_of_src _ _

private def lowerWindowReaderMap : lowerWindow ⟶
    (HomologicalComplex.single C up (0 : ℤ)).obj Q :=
  cokernel.desc tailInclusion lowerTailReaderMap lowerTailReaderMap_kills

private def upperWindowReaderMap : upperWindow ⟶
    (HomologicalComplex.single C up (1 : ℤ)).obj Q :=
  cokernel.desc tailUpperInclusion upperTailReaderMap upperTailReaderMap_kills

private abbrev lowerWindowReader : lowerWindow.X 0 ⟶ Q :=
  lowerWindowReaderMap.f 0 ≫ (HomologicalComplex.singleObjXSelf up (0 : ℤ) Q).hom

private abbrev upperWindowReader : upperWindow.X 1 ⟶ Q :=
  upperWindowReaderMap.f 1 ≫ (HomologicalComplex.singleObjXSelf up (1 : ℤ) Q).hom

private abbrev lowerWindowUnit : Q ⟶ lowerWindow.X 0 :=
  tailUnit 0 0 ≫ (cokernel.π tailInclusion).f 0

private abbrev upperWindowUnit : Q ⟶ upperWindow.X 1 :=
  tailUnit 1 1 ≫ (cokernel.π tailUpperInclusion).f 1

private lemma lowerWindowReader_projection :
    (cokernel.π tailInclusion).f 0 ≫ lowerWindowReader = tailZeroReader := by
  have h := HomologicalComplex.congr_hom
    (cokernel.π_desc tailInclusion lowerTailReaderMap lowerTailReaderMap_kills) 0
  change (cokernel.π tailInclusion).f 0 ≫ lowerWindowReaderMap.f 0 ≫
    (HomologicalComplex.singleObjXSelf up (0 : ℤ) Q).hom = tailZeroReader
  rw [← Category.assoc]
  simp only [HomologicalComplex.comp_f] at h
  rw [h]
  simp only [lowerTailReaderMap, HomologicalComplex.mkHomToSingle_f,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma upperWindowReader_projection :
    (cokernel.π tailUpperInclusion).f 1 ≫ upperWindowReader = tailOneReader := by
  have h := HomologicalComplex.congr_hom
    (cokernel.π_desc tailUpperInclusion upperTailReaderMap upperTailReaderMap_kills) 1
  change (cokernel.π tailUpperInclusion).f 1 ≫ upperWindowReaderMap.f 1 ≫
    (HomologicalComplex.singleObjXSelf up (1 : ℤ) Q).hom = tailOneReader
  rw [← Category.assoc]
  simp only [HomologicalComplex.comp_f] at h
  rw [h]
  simp only [upperTailReaderMap, HomologicalComplex.mkHomToSingle_f,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

private lemma lowerWindowUnit_reader : lowerWindowUnit ≫ lowerWindowReader = 𝟙 Q := by
  rw [Category.assoc, lowerWindowReader_projection, tailUnit_zero_reader]

private lemma upperWindowUnit_reader : upperWindowUnit ≫ upperWindowReader = 𝟙 Q := by
  rw [Category.assoc, upperWindowReader_projection, tailUnit_one_reader]

private lemma lowerWindowReader_unit : lowerWindowReader ≫ lowerWindowUnit =
    𝟙 (lowerWindow.X 0) := by
  apply (cancel_epi ((cokernel.π tailInclusion).f 0)).mp
  simp only [← Category.assoc, lowerWindowReader_projection, lowerWindowUnit,
    tailZeroReader_unit, Category.id_comp, Category.comp_id]

private lemma upperWindowReader_unit : upperWindowReader ≫ upperWindowUnit =
    𝟙 (upperWindow.X 1) := by
  apply (cancel_epi ((cokernel.π tailUpperInclusion).f 1)).mp
  simp only [← Category.assoc, upperWindowReader_projection, upperWindowUnit,
    tailOneReader_unit, Category.id_comp, Category.comp_id]

private def lowerWindowIso : lowerWindow.X 0 ≅ Q where
  hom := lowerWindowReader
  inv := lowerWindowUnit
  hom_inv_id := lowerWindowReader_unit
  inv_hom_id := lowerWindowUnit_reader

private def upperWindowIso : upperWindow.X 1 ≅ Q where
  hom := upperWindowReader
  inv := upperWindowUnit
  hom_inv_id := upperWindowReader_unit
  inv_hom_id := upperWindowUnit_reader

private lemma cell_differential :
    cellOneIso.hom.op ≫ (K.X 0).d 1 0 = cellZeroIso.hom.op := by
  let e₀ := (HomologicalComplex.eval Cᵒᵖ down (0 : ℤ)).mapIso resolutionZeroIso
  let e₁ := (HomologicalComplex.eval Cᵒᵖ down (0 : ℤ)).mapIso resolutionOneIso
  let z := HomologicalComplex.singleObjXSelf down (0 : ℤ) (op Q)
  change (z.inv ≫ e₁.inv) ≫ (resolutionDisk.d 1 0).f 0 = z.inv ≫ e₀.inv
  have hd : (resolutionDisk.d 1 0).f 0 = e₁.hom ≫ e₀.inv := by
    rw [disk_d_one_zero, HomologicalComplex.comp_f]
    rfl
  rw [hd]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

private lemma horizontal_cell_zero : (K.d 0 (-1)).f 1 = 0 :=
  (cell_isZero_of_horizontal (-1) 1 (by norm_num)).op.eq_of_tgt _ _

private lemma native_vertical_sign : ComplexShape.ε₂ down down down (0, 1) = 1 := by
  change (0 : ℤ).negOnePow = 1
  norm_num

private lemma original_signed_differential :
    (cellOneIso.hom.op ≫ K.ιTotal down 0 1 1 (by norm_num)) ≫
        (K.total down).d 1 0 =
      cellZeroIso.hom.op ≫ K.ιTotal down 0 0 0 (by norm_num) := by
  calc
    _ = cellOneIso.hom.op ≫ (K.d₁ down 0 1 0 + K.d₂ down 0 1 0) := by
      simp only [HomologicalComplex₂.total_d, Category.assoc,
        Preadditive.comp_add, HomologicalComplex₂.ι_D₁, HomologicalComplex₂.ι_D₂]
    _ = cellOneIso.hom.op ≫
        ((K.X 0).d 1 0 ≫ K.ιTotal down 0 0 0 (by norm_num)) := by
      rw [HomologicalComplex₂.d₁_eq K down
        (i₁ := (0 : ℤ)) (i₁' := (-1 : ℤ))
        (by change (-1 : ℤ) + 1 = 0; norm_num) 1 0 (by norm_num),
        HomologicalComplex₂.d₂_eq K down 0 resolutionRel 0 (by norm_num),
        horizontal_cell_zero, zero_comp, smul_zero, native_vertical_sign,
        one_smul, zero_add]
    _ = _ := by rw [← Category.assoc, cell_differential]

private lemma whole_signed_differential_reader :
    (K.dualResolutionTail 0).d 0 1 ≫ wholeDegreeOneReader = tailZeroReader := by
  have : (K.resolutionTail 0).HasTotal down := K.hasTotal_resolutionTail 0
  let T := HomologicalComplex₂.total.map (K.resolutionTailProjection 0) down
  have h₁ : wholeDegreeOneReader.op =
      cellOneIso.hom.op ≫ K.ιTotal down 0 1 1 (by norm_num) ≫ T.f 1 := by
    simp only [wholeDegreeOneReader, dualResolutionTailDegreeProjection,
      op_comp, Quiver.Hom.op_unop, Category.assoc, HomologicalComplex₂.ιTotal_map]
  have h₀ : tailZeroReader.op =
      cellZeroIso.hom.op ≫ K.ιTotal down 0 0 0 (by norm_num) ≫ T.f 0 := by
    simp only [tailZeroReader, dualResolutionTailDegreeProjection,
      op_comp, Quiver.Hom.op_unop, Category.assoc, HomologicalComplex₂.ιTotal_map]
  apply Quiver.Hom.op_inj
  rw [op_comp, h₁, h₀]
  change (cellOneIso.hom.op ≫ K.ιTotal down 0 1 1 (by norm_num) ≫ T.f 1) ≫
      ((K.resolutionTail 0).total down).d 1 0 =
    cellZeroIso.hom.op ≫ K.ιTotal down 0 0 0 (by norm_num) ≫ T.f 0
  rw [Category.assoc, T.comm, ← Category.assoc, original_signed_differential]

private lemma whole_unit_differential :
    tailUnit 0 0 ≫ (K.dualResolutionTail 0).d 0 1 =
      tailUnit 1 1 ≫ tailInclusion.f 1 := by
  have : Mono wholeDegreeOneReader := by
    change Mono wholeDegreeOneIso.hom
    infer_instance
  apply (cancel_mono wholeDegreeOneReader).mp
  simp only [Category.assoc, whole_signed_differential_reader, tailInclusion_reader,
    tailUnit_zero_reader, tailUnit_one_reader]

private lemma dualTailHom_zero (p : ℤ) :
    dualResolutionTailHom (0 : K ⟶ K) p = 0 := by
  have hz : resolutionTailHom (0 : K ⟶ K) p = 0 := by
    ext q r
    simp [resolutionTailHom, HomologicalComplex.stupidTruncMap]
  simp [dualResolutionTailHom, hz]

private lemma dualTailShiftHom_zero :
    dualResolutionTailShiftHom (0 : K ⟶ K) 0 = 0 := by
  rw [dualResolutionTailShiftHom_factor, dualTailHom_zero, comp_zero]

private abbrev tailContraction := dualResolutionTailShiftHomotopy nativeFlipContraction 0
private abbrev windowContraction :=
  dualResolutionFiniteWindowHomotopy nativeFlipContraction 0 1 (by norm_num)

private lemma tailContraction_reader :
    tailContraction.hom 1 0 ≫ tailZeroReader = tailOneReader := by
  have h := tailContraction.comm 1
  rw [dualResolutionTailShiftHom_id, dualTailShiftHom_zero,
    HomologicalComplex.zero_f] at h
  rw [HomologicalComplex.dNext_eq _ (show up.Rel (1 : ℤ) 2 by norm_num),
    HomologicalComplex.prevD_eq _ (show up.Rel (0 : ℤ) 1 by norm_num)] at h
  have hd : (K.dualResolutionTail 1).d 1 2 = 0 :=
    (tail_isZero_off_disk 1 2 (by norm_num) (by norm_num)).eq_of_tgt _ _
  rw [hd, zero_comp, zero_add, add_zero] at h
  have hr := congrArg (fun f => f ≫ wholeDegreeOneReader) h
  simpa only [Category.assoc, whole_signed_differential_reader,
    tailInclusion_reader] using hr.symm

private lemma windowContraction_unit :
    upperWindowUnit ≫ windowContraction.hom 1 0 ≫ lowerWindowReader = 𝟙 Q := by
  change (tailUnit 1 1 ≫ (cokernel.π tailUpperInclusion).f 1) ≫
    windowContraction.hom 1 0 ≫ lowerWindowReader = 𝟙 Q
  rw [Category.assoc, dualResolutionFiniteWindowHomotopy_projection,
    Category.assoc, lowerWindowReader_projection, tailContraction_reader,
    tailUnit_one_reader]

private lemma windowContraction_nonzero : windowContraction.hom 1 0 ≠ 0 := by
  intro h
  have hv := windowContraction_unit
  rw [h, comp_zero, zero_comp] at hv
  have h1 := ConcreteCategory.congr_hom hv (1 : ℚ)
  change (0 : ℚ) = 1 at h1
  norm_num at h1

private abbrev tailSequence : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.cokernelSequence tailInclusion

private lemma tailSequence_shortExact : tailSequence.ShortExact := by
  exact K.dualResolutionFiniteWindowShortComplex_shortExact 0 1 (by norm_num)

private abbrev boundary : lowerWindow.homology 0 ⟶ (K.dualResolutionTail 1).homology 1 :=
  tailSequence_shortExact.δ 0 1 (by norm_num)

private lemma lowerWindowUnit_cycle : lowerWindowUnit ≫ lowerWindow.d 0 1 = 0 :=
  lowerWindow_degree_one_isZero.eq_of_tgt _ _

private lemma upperTailUnit_cycle : tailUnit 1 1 ≫ (K.dualResolutionTail 1).d 1 2 = 0 :=
  (tail_isZero_off_disk 1 2 (by norm_num) (by norm_num)).eq_of_tgt _ _

private abbrev sourceCycleMap : Q ⟶ lowerWindow.cycles 0 :=
  lowerWindow.liftCycles lowerWindowUnit 1
    (up.next_eq' (show up.Rel (0 : ℤ) 1 by norm_num)) lowerWindowUnit_cycle

private abbrev targetCycleMap : Q ⟶ (K.dualResolutionTail 1).cycles 1 :=
  (K.dualResolutionTail 1).liftCycles (tailUnit 1 1) 2
    (up.next_eq' (show up.Rel (1 : ℤ) 2 by norm_num)) upperTailUnit_cycle

private abbrev sourceClassMap : Q ⟶ lowerWindow.homology 0 :=
  sourceCycleMap ≫ lowerWindow.homologyπ 0

private abbrev targetClassMap : Q ⟶ (K.dualResolutionTail 1).homology 1 :=
  targetCycleMap ≫ (K.dualResolutionTail 1).homologyπ 1

private abbrev targetClassReader : (K.dualResolutionTail 1).homology 1 ⟶ Q :=
  HomologicalComplex.homologyMap upperTailReaderMap 1 ≫
    (HomologicalComplex.singleObjHomologySelfIso up (1 : ℤ) Q).hom

private lemma targetCycleMap_reader :
    targetCycleMap ≫ HomologicalComplex.cyclesMap upperTailReaderMap 1 =
      (HomologicalComplex.singleObjCyclesSelfIso up (1 : ℤ) Q).inv := by
  apply (cancel_mono
    (((HomologicalComplex.single C up (1 : ℤ)).obj Q).iCycles 1)).mp
  rw [Category.assoc, HomologicalComplex.cyclesMap_i,
    ← Category.assoc, HomologicalComplex.liftCycles_i]
  simp only [upperTailReaderMap, HomologicalComplex.mkHomToSingle_f,
    Category.assoc, tailUnit_one_reader, Category.id_comp,
    HomologicalComplex.singleObjCyclesSelfIso_inv_iCycles]

private lemma targetClassMap_reader : targetClassMap ≫ targetClassReader = 𝟙 Q := by
  change (targetCycleMap ≫ (K.dualResolutionTail 1).homologyπ 1) ≫
    (HomologicalComplex.homologyMap upperTailReaderMap 1 ≫
      (HomologicalComplex.singleObjHomologySelfIso up (1 : ℤ) Q).hom) = 𝟙 Q
  rw [Category.assoc, HomologicalComplex.homologyπ_naturality_assoc,
    HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom,
    ← Category.assoc, targetCycleMap_reader, Iso.inv_hom_id]

private lemma actual_boundary_equation : sourceClassMap ≫ boundary = targetClassMap := by
  simpa only [sourceClassMap, targetClassMap, sourceCycleMap, targetCycleMap,
    Category.assoc] using
    tailSequence_shortExact.δ_eq 0 1 (show up.Rel (0 : ℤ) 1 by norm_num)
      lowerWindowUnit lowerWindowUnit_cycle
      (tailUnit 0 0) rfl
      (tailUnit 1 1) whole_unit_differential.symm 2
      (up.next_eq' (show up.Rel (1 : ℤ) 2 by norm_num))

private lemma boundary_unit : sourceClassMap ≫ boundary ≫ targetClassReader = 𝟙 Q := by
  rw [← Category.assoc, actual_boundary_equation, targetClassMap_reader]

private lemma boundary_nonzero : boundary ≠ 0 := by
  intro h
  have hv := boundary_unit
  rw [h, comp_zero, zero_comp] at hv
  have h1 := ConcreteCategory.congr_hom hv (1 : ℚ)
  change (0 : ℚ) = 1 at h1
  norm_num at h1

private lemma sourceClassMap_nonzero : sourceClassMap ≠ 0 := by
  intro h
  have hv := boundary_unit
  rw [h, zero_comp, zero_comp] at hv
  have h1 := ConcreteCategory.congr_hom hv (1 : ℚ)
  change (0 : ℚ) = 1 at h1
  norm_num at h1

example :
    (upperWindowIso.inv ≫ windowContraction.hom 1 0 ≫ lowerWindowIso.hom).hom
        (1 : ℚ) = 1 ∧
      windowContraction.hom 1 0 ≠ 0 ∧
      (sourceClassMap ≫ boundary ≫ targetClassReader).hom (1 : ℚ) = 1 ∧
      boundary ≠ 0 ∧ sourceClassMap ≠ 0 := by
  refine ⟨?_, windowContraction_nonzero, ?_, boundary_nonzero, sourceClassMap_nonzero⟩
  · change (upperWindowUnit ≫ windowContraction.hom 1 0 ≫ lowerWindowReader).hom
      (1 : ℚ) = 1
    rw [windowContraction_unit]
    rfl
  · rw [boundary_unit]
    rfl

end

end ResolutionProductTailRationalDiskTests
