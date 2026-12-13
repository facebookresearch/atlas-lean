/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ResolutionProductTailCoefficientInfinity
public import MathlibExt.Algebra.Homology.ResolutionProductTailZeroIso
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Nonzero integer classes in the original product total and infinity quotient

Two native single complexes give an integer bicomplex supported at `(0, 0)`.
Its total unit is lifted through the actual product cone and read by the
original cell projection. The native homology quotient, adjacent-tail
quotient and incoming-boundary quotient are formed before the constructed
infinity comparison. Scalar coefficient transformations have first-page,
total, infinity and homology-image-grade readouts `2` and `3` on this class.
No ordinary right-derived row comparison is used.
-/

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex HomologicalComplex₂
open CategoryTheory.SpectralSequence
open HomologicalComplex₂.ResolutionProductTailCommonBoundary
open HomologicalComplex₂.ResolutionProductTailCoefficient

namespace ResolutionProductTailIntegerScalarTests

noncomputable section

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev down := ComplexShape.down ℤ
private abbrev up := ComplexShape.up ℤ
private abbrev row := (HomologicalComplex.single Cᵒᵖ down (0 : ℤ)).obj (op Z)
private abbrev originalBicomplex :=
  (HomologicalComplex.single (ChainComplex Cᵒᵖ ℤ) down (0 : ℤ)).obj row
private abbrev K := (((𝟭 C).op.mapHomologicalComplex down).mapHomologicalComplex down).
  obj originalBicomplex
private abbrev T := K.dualResolutionTotal
private abbrev P := K.dualResolutionTail 0
private abbrev L := layer K 0
private abbrev point := (HomologicalComplex.single C up (0 : ℤ)).obj Z

private def cellIso : unop ((K.X 0).X 0) ≅ Z :=
  ((HomologicalComplex.eval Cᵒᵖ down (0 : ℤ)).mapIso
    (HomologicalComplex.singleObjXSelf down (0 : ℤ) row) ≪≫
      HomologicalComplex.singleObjXSelf down (0 : ℤ) (op Z)).unop

private lemma cell_zero_horizontal (q r : ℤ) (hq : q ≠ 0) :
    IsZero (unop ((K.X q).X r)) :=
  ((HomologicalComplex.eval Cᵒᵖ down r).map_isZero
    (HomologicalComplex.isZero_single_obj_X down (0 : ℤ) row q hq)).unop

private lemma cell_zero_resolution (q r : ℤ) (hr : r ≠ 0) :
    IsZero (unop ((K.X q).X r)) := by
  by_cases hq : q = 0
  · subst q
    exact ((HomologicalComplex.isZero_single_obj_X down (0 : ℤ) (op Z) r hr).
      of_iso ((HomologicalComplex.eval Cᵒᵖ down r).mapIso
        (HomologicalComplex.singleObjXSelf down (0 : ℤ) row))).unop
  · exact cell_zero_horizontal q r hq

private lemma negative_cells (q r : ℤ) (hr : r < 0) : IsZero ((K.X q).X r) :=
  (cell_zero_resolution q r (by omega)).op

private lemma horizontal_zero (q q' r : ℤ) : ((K.d q q').f r) = 0 := rfl

private lemma vertical_zero (q r r' : ℤ) : (K.X q).d r r' = 0 := by
  by_cases hq : q = 0 <;> simp [K, originalBicomplex, row, HomologicalComplex.single, hq]

private lemma total_hom_ext (n : ℤ) {A : C} {f g : A ⟶ T.X n}
    (h : ∀ q r : ℤ, ∀ hqr : q + r = n,
      f ≫ K.oppositeTotalProjection q r n hqr =
        g ≫ K.oppositeTotalProjection q r n hqr) : f = g := by
  have hop : f.op = g.op := by
    apply HomologicalComplex₂.total.hom_ext down
    intro q r hqr
    simpa only [oppositeTotalProjection, op_comp, Quiver.Hom.op_unop] using
      congrArg Quiver.Hom.op (h q r hqr)
  exact congrArg Quiver.Hom.unop hop

private lemma total_d_zero (n m : ℤ) : T.d n m = 0 := by
  by_cases hm : m = n + 1
  · subst m
    apply total_hom_ext (n + 1)
    intro q r h
    rw [K.oppositeTotal_d_projection q r n h]
    simp only [horizontal_zero, vertical_zero, unop_zero, comp_zero, smul_zero,
      zero_add, zero_comp]
  · exact T.shape n m (by change ¬ (n + 1 = m); omega)

private def cellUnit (q r : ℤ) : Z ⟶ unop ((K.X q).X r) :=
  if h : q = 0 ∧ r = 0 then
    cellIso.inv ≫ (K.XXIsoOfEq h.1.symm h.2.symm).unop.inv
  else 0

private def rawUnit : Z ⟶ T.X 0 :=
  (K.oppositeTotalPositiveFanIsLimit negative_cells 0).lift
    (Fan.mk Z (fun p : ℕ => cellUnit (0 - (p : ℤ)) (p : ℤ)))

private def rawReader : T.X 0 ⟶ Z :=
  K.oppositeTotalProjection 0 0 0 (by omega) ≫ cellIso.hom

@[reassoc]
private lemma rawUnit_reader : rawUnit ≫ rawReader = 𝟙 Z := by
  have h := (K.oppositeTotalPositiveFanIsLimit negative_cells 0).fac
    (Fan.mk Z (fun p : ℕ => cellUnit (0 - (p : ℤ)) (p : ℤ))) (Discrete.mk 0)
  have h0 : rawUnit ≫ K.oppositeTotalProjection 0 0 0 (by omega) = cellIso.inv := by
    simpa [rawUnit, oppositeTotalPositiveFan, cellUnit] using h
  rw [rawReader, ← Category.assoc, h0, Iso.inv_hom_id]

private def unitComplex : point ⟶ T :=
  HomologicalComplex.mkHomFromSingle rawUnit
    (fun m _ => by rw [total_d_zero]; exact comp_zero)

private def readerComplex : T ⟶ point :=
  HomologicalComplex.mkHomToSingle rawReader
    (fun n _ => by rw [total_d_zero]; exact zero_comp)

private lemma unit_reader_complex : unitComplex ≫ readerComplex = 𝟙 point := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [unitComplex, readerComplex, comp_f, mkHomFromSingle_f, mkHomToSingle_f,
    Category.assoc, rawUnit_reader_assoc, Category.id_comp, Iso.hom_inv_id, id_f]

private abbrev pointHomologyIso := HomologicalComplex.singleObjHomologySelfIso up (0 : ℤ) Z
private def totalClass : Z ⟶ T.homology 0 :=
  pointHomologyIso.inv ≫ homologyMap unitComplex 0
private def totalReader : T.homology 0 ⟶ Z :=
  homologyMap readerComplex 0 ≫ pointHomologyIso.hom

private lemma totalClass_raw_quotient : totalClass =
    T.liftCycles rawUnit (up.next 0) rfl
      (by rw [total_d_zero]; exact comp_zero) ≫ T.homologyπ 0 := by
  let c := T.liftCycles rawUnit (up.next 0) rfl (by rw [total_d_zero]; exact comp_zero)
  have hc : (HomologicalComplex.singleObjCyclesSelfIso up (0 : ℤ) Z).inv ≫
      cyclesMap unitComplex 0 = c := by
    apply (cancel_mono (T.iCycles 0)).1
    simp only [c, Category.assoc, cyclesMap_i, singleObjCyclesSelfIso_inv_iCycles_assoc,
      unitComplex, mkHomFromSingle_f, Iso.inv_hom_id_assoc, liftCycles_i]
  rw [totalClass, ← singleObjCyclesSelfIso_inv_homologyπ, Category.assoc,
    homologyπ_naturality, ← Category.assoc, hc]

private lemma totalClass_reader : totalClass ≫ totalReader = 𝟙 Z := by
  calc
    _ = pointHomologyIso.inv ≫ homologyMap (unitComplex ≫ readerComplex) 0 ≫
        pointHomologyIso.hom := by simp only [totalClass, totalReader,
          homologyMap_comp, Category.assoc]
    _ = 𝟙 Z := by rw [unit_reader_complex, homologyMap_id]; simp

private instance : IsIso (K.dualResolutionTailInclusion 0) :=
  K.isIso_dualResolutionTailInclusion_zero negative_cells

private def tailClass : Z ⟶ P.homology 0 :=
  totalClass ≫ homologyMap (inv (K.dualResolutionTailInclusion 0)) 0
private def tailReader : P.homology 0 ⟶ Z :=
  homologyMap (K.dualResolutionTailInclusion 0) 0 ≫ totalReader
private def tailReaderComplex : P ⟶ point := K.dualResolutionTailInclusion 0 ≫ readerComplex

private lemma tailClass_reader : tailClass ≫ tailReader = 𝟙 Z := by
  simp only [tailClass, tailReader, Category.assoc, ← homologyMap_comp_assoc,
    IsIso.inv_hom_id, homologyMap_id, Category.id_comp]
  exact totalClass_reader

private lemma nextTail_zero : IsZero (K.dualResolutionTail 1) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.Hom.ext
  funext n
  change (𝟙 (K.dualResolutionTail 1)).f n = (0 : K.dualResolutionTail 1 ⟶ _).f n
  apply K.dualResolutionTailDegree_hom_ext 1 n
  intro q r h
  by_cases hr : r < 1
  · rw [K.dualResolutionTailDegreeProjection_eq_zero 1 q r n h hr]
    simp
  · exact (cell_zero_resolution q r (by omega)).eq_of_tgt _ _

private def layerReaderComplex : L ⟶ point :=
  cokernel.desc (K.dualResolutionTailMap 0 1 (by omega)) tailReaderComplex
    (nextTail_zero.eq_of_src _ _)
private def layerClass : Z ⟶ L.homology 0 :=
  tailClass ≫ homologyMap (cokernel.π (K.dualResolutionTailMap 0 1 (by omega))) 0
private def layerReader : L.homology 0 ⟶ Z :=
  homologyMap layerReaderComplex 0 ≫ pointHomologyIso.hom

private lemma layer_projection_reader :
    homologyMap (cokernel.π (K.dualResolutionTailMap 0 1 (by omega))) 0 ≫
      layerReader = tailReader := by
  rw [layerReader, ← Category.assoc, ← homologyMap_comp, layerReaderComplex, cokernel.π_desc]
  simp only [tailReader, tailReaderComplex, totalReader, homologyMap_comp, Category.assoc]

private lemma layerClass_reader : layerClass ≫ layerReader = 𝟙 Z := by
  rw [layerClass, Category.assoc, layer_projection_reader, tailClass_reader]

private abbrev boundary := incomingBoundary K 0 0 ≫
  CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
    (connecting K 0 0) (finiteComparison K 1 1)
private def detectedClass : Z ⟶ (commonBoundarySequence K 0 0).X₂ :=
  tailClass ≫ cycleProjection K 0 0 ≫
    CategoryTheory.KernelCompositeBoundaryQuotient.inclusion
      (connecting K 0 0) (finiteComparison K 1 1) ≫ cokernel.π boundary
private def detectedReader : (commonBoundarySequence K 0 0).X₂ ⟶ Z :=
  cokernel.desc boundary (kernel.ι (inverseConnecting K 0 0) ≫ layerReader)
    (((homologyFunctor C up (-1)).map_isZero
      (isZero_cokernel_of_epi (K.dualResolutionTailInclusion 0))).eq_of_src _ _)

private lemma detected_projection_reader : cokernel.π boundary ≫ detectedReader =
    kernel.ι (inverseConnecting K 0 0) ≫ layerReader := cokernel.π_desc _ _ _

private lemma detectedClass_reader : detectedClass ≫ detectedReader = 𝟙 Z := by
  simp only [detectedClass, Category.assoc, detected_projection_reader,
    CategoryTheory.KernelCompositeBoundaryQuotient.inclusion_ι_assoc,
    cycleProjection_ι_assoc]
  simpa only [layerClass, Category.assoc] using layerClass_reader

private abbrev firstIso := finiteStageFirstLayerIso K 0 0
private def firstClass := layerClass ≫ firstIso.inv
private def firstReader := firstIso.hom ≫ layerReader
private abbrev infinityIso := originalInitialInfinityDetectedIsoAll K negative_cells 0 0
private def infinityClass := detectedClass ≫ infinityIso.inv
private def infinityReader := infinityIso.hom ≫ detectedReader
private def gradeClass := tailClass ≫ factorThruImage (toTotal K 0 0) ≫
  cokernel.π (imageStep K 0 0)

private lemma infinityClass_reader : infinityClass ≫ infinityReader = 𝟙 Z := by
  simp only [infinityClass, infinityReader, Category.assoc, Iso.inv_hom_id_assoc]
  exact detectedClass_reader

private lemma originalGrade_class :
    gradeClass ≫ gradeToInfinity (F := 𝟭 C) originalBicomplex negative_cells 0 0 =
      infinityClass := by
  simpa only [gradeClass, gradeToInfinity, infinityClass, detectedClass, Category.assoc] using
    congrArg (fun f => tailClass ≫ f ≫ infinityIso.inv)
      (gradeToFiniteDetectedQuotient_cover K 0 0)

private def coefficient (n : ℤ) : 𝟭 C ⟶ 𝟭 C := n • 𝟙 (𝟭 C)

private lemma totalMap_scalar (n : ℤ) :
    totalMap originalBicomplex (coefficient n) = n • 𝟙 T := by
  apply HomologicalComplex.Hom.ext
  funext m
  apply total_hom_ext m
  intro q r h
  rw [totalMap_projection]
  simp only [coefficient, NatTrans.app_zsmul, NatTrans.id_app,
    HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

private lemma tailMap_scalar (n : ℤ) :
    tailMap originalBicomplex (coefficient n) 0 = n • 𝟙 P := by
  apply HomologicalComplex.Hom.ext
  funext m
  apply K.dualResolutionTailDegree_hom_ext 0 m
  intro q r h
  rw [tailMap_projection]
  simp only [coefficient, NatTrans.app_zsmul, NatTrans.id_app,
    HomologicalComplex.zsmul_f_apply, HomologicalComplex.id_f, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.comp_id, Category.id_comp]

private lemma layerMap_scalar (n : ℤ) :
    layerMap originalBicomplex (coefficient n) 0 = n • 𝟙 L := by
  apply (cancel_epi (cokernel.π (K.dualResolutionTailMap 0 1 (by omega)))).1
  rw [layerMap_π, tailMap_scalar]
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, Category.comp_id]

private lemma layerHomologyMap_scalar (n : ℤ) :
    homologyMap (layerMap originalBicomplex (coefficient n) 0) 0 = n • 𝟙 (L.homology 0) := by
  change (homologyFunctor C up 0).map _ = _
  rw [layerMap_scalar, Functor.map_zsmul, Functor.map_id]

private lemma detectedMap_reader (n : ℤ) :
    detectedQuotientMap originalBicomplex (coefficient n) 0 0 ≫ detectedReader =
      n • detectedReader := by
  apply (cancel_epi (cokernel.π boundary)).1
  calc
    _ = (detectedKernelMap originalBicomplex (coefficient n) 0 0 ≫ cokernel.π boundary) ≫
        detectedReader := by rw [← Category.assoc, detectedQuotientMap_π]
    _ = detectedKernelMap originalBicomplex (coefficient n) 0 0 ≫
        (kernel.ι (inverseConnecting K 0 0) ≫ layerReader) := by
      rw [Category.assoc, detected_projection_reader]
    _ = (kernel.ι (inverseConnecting K 0 0) ≫
        homologyMap (layerMap originalBicomplex (coefficient n) 0) 0) ≫ layerReader := by
      rw [← Category.assoc, detectedKernelMap_ι]
    _ = cokernel.π boundary ≫ n • detectedReader := by
      simp only [layerHomologyMap_scalar, Category.assoc, Preadditive.comp_zsmul,
        Preadditive.zsmul_comp, Category.id_comp, detected_projection_reader]

private lemma first_reader_scalar (n : ℤ) :
    firstClass ≫ ((spectralSequenceMap originalBicomplex (coefficient n)).hom 1 le_rfl).
      f (0, 0) ≫ firstReader = n • 𝟙 Z := by
  simp only [firstClass, firstReader, Category.assoc, firstPage_naturality_assoc,
    Iso.inv_hom_id_assoc, layerHomologyMap_scalar, Preadditive.comp_zsmul,
    Preadditive.zsmul_comp, Category.id_comp, layerClass_reader]

private lemma infinity_reader_scalar (n : ℤ) :
    infinityClass ≫ infinityMap originalBicomplex (coefficient n) 0 0 ≫ infinityReader =
      n • 𝟙 Z := by
  simp only [infinityClass, infinityReader, Category.assoc,
    infinityDetectedIso_naturality_assoc originalBicomplex (coefficient n) negative_cells,
    Iso.inv_hom_id_assoc, detectedMap_reader, Preadditive.comp_zsmul, detectedClass_reader]

private lemma total_reader_scalar (n : ℤ) :
    totalClass ≫ homologyMap (totalMap originalBicomplex (coefficient n)) 0 ≫ totalReader =
      n • 𝟙 Z := by
  change totalClass ≫ (homologyFunctor C up 0).map _ ≫ totalReader = _
  simp only [totalMap_scalar, Functor.map_zsmul, Functor.map_id,
    Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.id_comp, totalClass_reader]

private lemma grade_reader_scalar (n : ℤ) :
    gradeClass ≫ gradeMap originalBicomplex (coefficient n) 0 0 ≫
      gradeToInfinity (F := 𝟭 C) originalBicomplex negative_cells 0 0 ≫ infinityReader =
        n • 𝟙 Z := by
  calc
    _ = (gradeClass ≫ gradeToInfinity (F := 𝟭 C) originalBicomplex negative_cells 0 0) ≫
        infinityMap originalBicomplex (coefficient n) 0 0 ≫ infinityReader := by
      simp only [Category.assoc, gradeToInfinity_naturality_assoc]
    _ = n • 𝟙 Z := by rw [originalGrade_class]; exact infinity_reader_scalar n

example : (totalClass ≫ totalReader).hom (1 : ℤ) = 1 :=
  congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) totalClass_reader

example : (firstClass ≫ ((spectralSequenceMap originalBicomplex (coefficient 2)).hom
    1 le_rfl).f (0, 0) ≫ firstReader).hom (1 : ℤ) = 2 :=
  congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) (first_reader_scalar 2)

example : (firstClass ≫ ((spectralSequenceMap originalBicomplex (coefficient 3)).hom
    1 le_rfl).f (0, 0) ≫ firstReader).hom (1 : ℤ) = 3 :=
  congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) (first_reader_scalar 3)

example : (infinityClass ≫ infinityMap originalBicomplex (coefficient 2) 0 0 ≫
    infinityReader).hom (1 : ℤ) = 2 :=
  congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) (infinity_reader_scalar 2)

example : (infinityClass ≫ infinityMap originalBicomplex (coefficient 3) 0 0 ≫
    infinityReader).hom (1 : ℤ) = 3 :=
  congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) (infinity_reader_scalar 3)

example : (gradeClass ≫ gradeToInfinity (F := 𝟭 C) originalBicomplex negative_cells 0 0 ≫
    infinityReader).hom (1 : ℤ) = 1 := by
  simpa only [originalGrade_class] using
    congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) infinityClass_reader

example : totalClass.hom (1 : ℤ) ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) totalClass_reader
  change totalReader.hom (totalClass.hom 1) = 1 at h0
  rw [h, map_zero] at h0
  norm_num at h0

example : infinityClass.hom (1 : ℤ) ≠ 0 := by
  intro h
  have h0 := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) infinityClass_reader
  change infinityReader.hom (infinityClass.hom 1) = 1 at h0
  rw [h, map_zero] at h0
  norm_num at h0

private lemma infinityMap_ne_id {n : ℤ} (hn : n ≠ 1) :
    infinityMap originalBicomplex (coefficient n) 0 0 ≠ 𝟙 _ := by
  intro h
  have h0 := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) (infinity_reader_scalar n)
  rw [h, Category.id_comp, infinityClass_reader] at h0
  have h1 : (1 : ℤ) = n := by simpa [smul_eq_mul] using h0
  exact hn h1.symm

example : infinityMap originalBicomplex (coefficient 2) 0 0 ≠ 𝟙 _ :=
  infinityMap_ne_id (by norm_num)

example : infinityMap originalBicomplex (coefficient 3) 0 0 ≠ 𝟙 _ :=
  infinityMap_ne_id (by norm_num)


/-!
## Composition on the original integer class

The actual kernel and cokernel projections determine each coefficient map.
The native recursive-stage and infinity-map composition laws then carry the
two successive scalar transformations to multiplication by six. The same
original total class and homology-image grade supply all the readouts below.
-/

private abbrev S := K.dualResolutionTailSpectralSequence
private abbrev firstMap (n : ℤ) :=
  ((spectralSequenceMap originalBicomplex (coefficient n)).hom 1 le_rfl).f (0, 0)
private abbrev infMap (n : ℤ) := infinityMap originalBicomplex (coefficient n) 0 0
private def sequentialSpectralMap : S ⟶ S :=
  spectralSequenceMap originalBicomplex (coefficient 2) ≫
    spectralSequenceMap originalBicomplex (coefficient 3)

private lemma coefficient_product (a b : ℤ) :
    coefficient a ≫ coefficient b = coefficient (a * b) := by
  simp only [coefficient, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, smul_smul]

private lemma bicomplex_coefficient_comp (a b : ℤ) :
    bicomplexMap originalBicomplex (coefficient a ≫ coefficient b) =
      bicomplexMap originalBicomplex (coefficient b) ≫
        bicomplexMap originalBicomplex (coefficient a) := by
  apply HomologicalComplex.Hom.ext
  funext q
  apply HomologicalComplex.Hom.ext
  funext r
  simp only [bicomplexMap_f_f, NatTrans.comp_app, HomologicalComplex.comp_f, op_comp]

private lemma total_coefficient_comp (a b : ℤ) :
    totalMap originalBicomplex (coefficient a ≫ coefficient b) =
      totalMap originalBicomplex (coefficient a) ≫
        totalMap originalBicomplex (coefficient b) := by
  dsimp only [totalMap]
  rw [bicomplex_coefficient_comp, oppositeTotalMap_comp]

private lemma kernel_coefficient_scalar (n : ℤ) :
    detectedKernelMap originalBicomplex (coefficient n) 0 0 =
      n • 𝟙 (kernel (inverseConnecting K 0 0)) := by
  apply (cancel_mono (kernel.ι (inverseConnecting K 0 0))).1
  rw [detectedKernelMap_ι, layerHomologyMap_scalar]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

private lemma quotient_coefficient_scalar (n : ℤ) :
    detectedQuotientMap originalBicomplex (coefficient n) 0 0 =
      n • 𝟙 ((commonBoundarySequence K 0 0).X₂) := by
  apply (cancel_epi (cokernel.π boundary)).1
  rw [detectedQuotientMap_π, kernel_coefficient_scalar]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

private lemma infinity_coefficient_scalar (n : ℤ) :
    infMap n = n • 𝟙 (initialPageInfinity S (0, 0)) := by
  apply (cancel_mono infinityIso.hom).1
  rw [infMap, infinityDetectedIso_naturality originalBicomplex (coefficient n) negative_cells,
    quotient_coefficient_scalar]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

private lemma first_coefficient_scalar (n : ℤ) :
    firstMap n = n • 𝟙 ((S.page 1 le_rfl).X (0, 0)) := by
  apply (cancel_mono firstIso.hom).1
  rw [firstMap, firstPage_naturality, layerHomologyMap_scalar]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

private lemma total_homology_coefficient_scalar (n : ℤ) :
    homologyMap (totalMap originalBicomplex (coefficient n)) 0 = n • 𝟙 (T.homology 0) := by
  change (homologyFunctor C up 0).map _ = _
  rw [totalMap_scalar, Functor.map_zsmul, Functor.map_id]

private lemma image_coefficient_scalar (n : ℤ) :
    imagePieceMap originalBicomplex (coefficient n) 0 0 = n • 𝟙 (imagePiece K 0 0) := by
  apply (cancel_mono (image.ι (toTotal K 0 0))).1
  simp only [imagePieceMap, CategoryTheory.KernelBoundaryImageQuotient.targetImageMap_ι]
  rw [total_homology_coefficient_scalar]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

private lemma grade_coefficient_scalar (n : ℤ) :
    gradeMap originalBicomplex (coefficient n) 0 0 = n • 𝟙 (grade K 0 0) := by
  apply (cancel_epi (cokernel.π (imageStep K 0 0))).1
  rw [gradeMap_π, image_coefficient_scalar]
  simp only [Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.comp_id, Category.id_comp]

private lemma first_composite_six :
    (sequentialSpectralMap.hom 1 le_rfl).f (0, 0) = firstMap 6 := by
  simp only [sequentialSpectralMap, CategoryTheory.SpectralSequence.comp_hom,
    HomologicalComplex.comp_f]
  change firstMap 2 ≫ firstMap 3 = firstMap 6
  simp only [first_coefficient_scalar, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Category.id_comp, smul_smul]

private lemma infinity_composite_six :
    initialPageInfinityMap sequentialSpectralMap (0, 0) = infMap 6 := by
  rw [sequentialSpectralMap, initialPageInfinityMap_comp]
  change infMap 2 ≫ infMap 3 = infMap 6
  simp only [infinity_coefficient_scalar, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Category.id_comp, smul_smul]

private lemma grade_composite_six :
    gradeMap originalBicomplex (coefficient 2) 0 0 ≫
      gradeMap originalBicomplex (coefficient 3) 0 0 =
        gradeMap originalBicomplex (coefficient 6) 0 0 := by
  simp only [grade_coefficient_scalar, Preadditive.zsmul_comp,
    Preadditive.comp_zsmul, Category.id_comp, smul_smul]

private lemma recursive_stage_comp (k : ℕ) :
    (initialPageStageMap sequentialSpectralMap (0, 0) k).hom =
      (initialPageStageMap (spectralSequenceMap originalBicomplex (coefficient 2)) (0, 0) k).hom ≫
        (initialPageStageMap (spectralSequenceMap originalBicomplex (coefficient 3)) (0, 0) k).hom :=
  initialPageStageMap_comp _ _ _ _

private lemma composite_original_grade :
    gradeClass ≫ gradeMap originalBicomplex (coefficient 2) 0 0 ≫
      gradeMap originalBicomplex (coefficient 3) 0 0 ≫
        gradeToInfinity (F := 𝟭 C) originalBicomplex negative_cells 0 0 =
          infinityClass ≫ initialPageInfinityMap sequentialSpectralMap (0, 0) := by
  simp only [Category.assoc, gradeToInfinity_naturality_assoc,
    gradeToInfinity_naturality, infinityMap, ← initialPageInfinityMap_comp]
  change gradeClass ≫ gradeToInfinity (F := 𝟭 C) originalBicomplex negative_cells 0 0 ≫
    initialPageInfinityMap sequentialSpectralMap (0, 0) = _
  rw [← Category.assoc, originalGrade_class]

private lemma total_composite_reader :
    totalClass ≫ homologyMap (totalMap originalBicomplex (coefficient 2) ≫
      totalMap originalBicomplex (coefficient 3)) 0 ≫ totalReader = 6 • 𝟙 Z := by
  rw [← total_coefficient_comp, coefficient_product]
  exact total_reader_scalar 6

private lemma first_composite_reader :
    firstClass ≫ (sequentialSpectralMap.hom 1 le_rfl).f (0, 0) ≫ firstReader = 6 • 𝟙 Z := by
  rw [first_composite_six]
  exact first_reader_scalar 6

private lemma recursive_composite_reader (k : ℕ) :
    (initialPageStageMap (spectralSequenceMap originalBicomplex (coefficient 2)) (0, 0) k).hom ≫
      (initialPageStageMap (spectralSequenceMap originalBicomplex (coefficient 3)) (0, 0) k).hom ≫
        (initialPageStage S (0, 0) k).incl ≫ firstReader =
          (initialPageStage S (0, 0) k).incl ≫ firstMap 6 ≫ firstReader := by
  calc
    _ = ((initialPageStageMap (spectralSequenceMap originalBicomplex (coefficient 2)) (0, 0) k).hom ≫
        (initialPageStageMap (spectralSequenceMap originalBicomplex (coefficient 3)) (0, 0) k).hom) ≫
          (initialPageStage S (0, 0) k).incl ≫ firstReader := by simp only [Category.assoc]
    _ = (initialPageStageMap sequentialSpectralMap (0, 0) k).hom ≫
        (initialPageStage S (0, 0) k).incl ≫ firstReader := by rw [← recursive_stage_comp]
    _ = _ := by
      rw [initialPageStageMap_incl_assoc]
      change (initialPageStage S (0, 0) k).incl ≫
        (sequentialSpectralMap.hom 1 le_rfl).f (0, 0) ≫ firstReader = _
      rw [first_composite_six]

private lemma recursive_zero_composite_reader :
    firstClass ≫ (initialPageStageMap sequentialSpectralMap (0, 0) 0).hom ≫ firstReader =
      6 • 𝟙 Z := by
  change firstClass ≫ (sequentialSpectralMap.hom 1 le_rfl).f (0, 0) ≫ firstReader = _
  exact first_composite_reader

private lemma infinity_composite_reader :
    infinityClass ≫ initialPageInfinityMap sequentialSpectralMap (0, 0) ≫ infinityReader =
      6 • 𝟙 Z := by
  rw [infinity_composite_six]
  exact infinity_reader_scalar 6

private lemma grade_composite_reader :
    gradeClass ≫ gradeMap originalBicomplex (coefficient 2) 0 0 ≫
      gradeMap originalBicomplex (coefficient 3) 0 0 ≫
        gradeToInfinity (F := 𝟭 C) originalBicomplex negative_cells 0 0 ≫ infinityReader =
          6 • 𝟙 Z := by
  calc
    _ = (gradeClass ≫ gradeMap originalBicomplex (coefficient 2) 0 0 ≫
        gradeMap originalBicomplex (coefficient 3) 0 0 ≫
          gradeToInfinity (F := 𝟭 C) originalBicomplex negative_cells 0 0) ≫ infinityReader := by
      simp only [Category.assoc]
    _ = 6 • 𝟙 Z := by rw [composite_original_grade]; exact infinity_composite_reader

private lemma infinity_zero : infMap 0 = 0 := by
  simp only [infinity_coefficient_scalar, zero_smul]

private lemma infinity_identity : infMap 1 = initialPageInfinityMap (𝟙 S) (0, 0) := by
  simp only [infinity_coefficient_scalar, one_smul, initialPageInfinityMap_id]

example : (totalClass ≫ homologyMap (totalMap originalBicomplex (coefficient 2) ≫
    totalMap originalBicomplex (coefficient 3)) 0 ≫ totalReader).hom (1 : ℤ) = 6 :=
  congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) total_composite_reader

example : (firstClass ≫ (sequentialSpectralMap.hom 1 le_rfl).f (0, 0) ≫
    firstReader).hom (1 : ℤ) = 6 :=
  congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) first_composite_reader

example : (firstClass ≫ (initialPageStageMap sequentialSpectralMap (0, 0) 0).hom ≫
    firstReader).hom (1 : ℤ) = 6 :=
  congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) recursive_zero_composite_reader

example : (firstClass ≫ (initialPageStageMap (𝟙 S) (0, 0) 0).hom ≫
    firstReader).hom (1 : ℤ) = 1 := by
  have h : firstClass ≫ (initialPageStageMap (𝟙 S) (0, 0) 0).hom ≫ firstReader = 𝟙 Z := by
    simp only [initialPageStageMap_id, Category.id_comp, firstClass, firstReader,
      Category.assoc, Iso.inv_hom_id_assoc, layerClass_reader]
  exact congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) h

example : (infinityClass ≫ initialPageInfinityMap sequentialSpectralMap (0, 0) ≫
    infinityReader).hom (1 : ℤ) = 6 :=
  congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) infinity_composite_reader

example : (gradeClass ≫ gradeMap originalBicomplex (coefficient 2) 0 0 ≫
    gradeMap originalBicomplex (coefficient 3) 0 0 ≫
      gradeToInfinity (F := 𝟭 C) originalBicomplex negative_cells 0 0 ≫
        infinityReader).hom (1 : ℤ) = 6 :=
  congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) grade_composite_reader

example : (infinityClass ≫ infMap 0 ≫ infinityReader).hom (1 : ℤ) = 0 := by
  simpa only [infinity_zero, comp_zero, zero_comp, ModuleCat.hom_zero, LinearMap.zero_apply]

example : (infinityClass ≫ infMap 1 ≫ infinityReader).hom (1 : ℤ) = 1 := by
  have h : infinityClass ≫ infMap 1 ≫ infinityReader = 𝟙 Z := by
    simp only [infinity_identity, initialPageInfinityMap_id, Category.id_comp, infinityClass_reader]
  exact congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) h

example : infMap 0 ≫ initialPageInfinityMap sequentialSpectralMap (0, 0) = 0 := by
  rw [infinity_zero, zero_comp]

example : infMap 1 ≫ initialPageInfinityMap sequentialSpectralMap (0, 0) = infMap 6 := by
  rw [infinity_identity, initialPageInfinityMap_id, Category.id_comp, infinity_composite_six]

example : gradeMap originalBicomplex (coefficient 0) 0 0 = 0 := by
  simp only [grade_coefficient_scalar, zero_smul]

example : gradeMap originalBicomplex (coefficient 1) 0 0 = 𝟙 (grade K 0 0) := by
  simp only [grade_coefficient_scalar, one_smul]

example : initialPageInfinityMap sequentialSpectralMap (0, 0) ≠ 𝟙 _ := by
  rw [infinity_composite_six]
  exact infinityMap_ne_id (by norm_num)

example : initialPageInfinityMap sequentialSpectralMap (0, 0) ≠ 0 := by
  intro h
  have h6 := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) infinity_composite_reader
  rw [h, comp_zero, zero_comp] at h6
  norm_num at h6

end

end ResolutionProductTailIntegerScalarTests
