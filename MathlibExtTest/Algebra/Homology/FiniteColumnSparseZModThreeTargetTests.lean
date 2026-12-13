/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.FiniteColumnProductRowTarget
public import MathlibExt.Algebra.Homology.HomologicalComplexTargetUnop
public import MathlibExt.Algebra.Homology.IntegerVerticalSignTwistTarget
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Limits
public meta import Mathlib.Tactic.NormNum

/-!
# A sparse integer product-total class with coefficients modulo three

Two single complexes put the original coefficient at horizontal degree -1 and
resolution degree 1. The chosen product total, tail and adjacent cokernel give
class 1 on the physical first page at (1,-1). The integer untwisting phase sends
it to 2. The exact module-to-abelian-group target retains these projections.
-/

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex HomologicalComplex₂
open HomologicalComplex₂.ResolutionProductTailCoefficient

namespace MathlibExtTest.FiniteColumnSparseZModThreeTargetTests
noncomputable section

private abbrev C := ModuleCat.{0} ℤ
private abbrev E := AddCommGrpCat.{0}
private abbrev A : C := ModuleCat.of ℤ (ZMod 3)
private abbrev down := ComplexShape.down ℤ
private abbrev up := ComplexShape.up ℤ
private abbrev row := (single Cᵒᵖ down (1 : ℤ)).obj (op A)
private abbrev K := (single (ChainComplex Cᵒᵖ ℤ) down (-1 : ℤ)).obj row

private abbrev R := (K.flip.X 1).unop
private abbrev B := (K.flip.verticalHomologyComplexOfShapes (-1)).unop
private abbrev point (i : ℤ) := (single C up i).obj A
private abbrev pointHomology (i : ℤ) := singleObjHomologySelfIso up i A

private def cellIso : unop ((K.X (-1)).X 1) ≅ A :=
  (((eval Cᵒᵖ down (1 : ℤ)).mapIso (singleObjXSelf down (-1 : ℤ) row) ≪≫
    singleObjXSelf down (1 : ℤ) (op A)).unop).symm

private theorem cell_zero_horizontal (q r : ℤ) (hq : q ≠ -1) :
    IsZero ((K.X q).X r) :=
  (eval Cᵒᵖ down r).map_isZero (isZero_single_obj_X down (-1 : ℤ) row q hq)

private theorem cell_zero_resolution (q r : ℤ) (hr : r ≠ 1) :
    IsZero ((K.X q).X r) := by
  by_cases hq : q = -1
  · subst q
    exact (isZero_single_obj_X down (1 : ℤ) (op A) r hr).of_iso
      ((eval Cᵒᵖ down r).mapIso (singleObjXSelf down (-1 : ℤ) row))
  · exact cell_zero_horizontal q r hq

private theorem negative_cells (q r : ℤ) (hr : r < 0) : IsZero ((K.X q).X r) :=
  cell_zero_resolution q r (by omega)

private theorem upper_cells (q r : ℤ) (hr : 2 ≤ r) : IsZero ((K.X q).X r) :=
  cell_zero_resolution q r (by omega)

private instance : K.HasTotal down :=
  hasTotal_map_of_finiteColumns K (𝟭 C) negative_cells 2 upper_cells

private abbrev T := K.oppositeTotalComplex
private abbrev P := K.dualResolutionTail 1
private abbrev L := layer K 1

private theorem horizontal_zero (q q' r : ℤ) : (K.d q q').f r = 0 := rfl

private theorem vertical_zero (q r r' : ℤ) : (K.X q).d r r' = 0 := by
  by_cases hq : q = -1 <;> simp [K, row, single, hq]

private theorem total_hom_ext (n : ℤ) {X : C} {f g : X ⟶ T.X n}
    (h : ∀ q r : ℤ, ∀ hqr : q + r = n,
      f ≫ K.oppositeTotalProjection q r n hqr = g ≫ K.oppositeTotalProjection q r n hqr) :
    f = g := by
  have hop : f.op = g.op := by
    apply HomologicalComplex₂.total.hom_ext down
    intro q r hqr
    simpa only [oppositeTotalProjection, op_comp, Quiver.Hom.op_unop] using
      congrArg Quiver.Hom.op (h q r hqr)
  exact congrArg Quiver.Hom.unop hop

private theorem total_d_zero (n m : ℤ) : T.d n m = 0 := by
  by_cases hm : m = n + 1
  · subst m
    apply total_hom_ext (n + 1)
    intro q r h
    rw [K.oppositeTotal_d_projection q r n h]
    simp only [horizontal_zero, vertical_zero, unop_zero, comp_zero, smul_zero,
      zero_add, zero_comp]
  · exact T.shape n m (by change ¬ (n + 1 = m); omega)

private theorem tail_d_zero (n m : ℤ) : P.d n m = 0 := by
  apply (cancel_mono ((K.dualResolutionTailInclusion 1).f m)).1
  rw [zero_comp, ← HomologicalComplex.Hom.comm, total_d_zero, comp_zero]

private theorem row_d_zero (n m : ℤ) : R.d n m = 0 := by
  change ((K.d m n).f 1).unop = 0
  rw [horizontal_zero, unop_zero]

private def cellUnit (q r : ℤ) : A ⟶ unop ((K.X q).X r) :=
  if h : q = -1 ∧ r = 1 then
    cellIso.inv ≫ (K.XXIsoOfEq h.1.symm h.2.symm).unop.inv
  else 0

private def totalUnit : A ⟶ T.X 0 :=
  (K.oppositeTotalPositiveFanIsLimit negative_cells 0).lift
    (Fan.mk A (fun p : ℕ => cellUnit (0 - (p : ℤ)) (p : ℤ)))

private def totalDegreeReader : T.X 0 ⟶ A :=
  K.oppositeTotalProjection (-1) 1 0 (by omega) ≫ cellIso.hom

private theorem totalUnit_projection :
    totalUnit ≫ K.oppositeTotalProjection (-1) 1 0 (by omega) = cellIso.inv := by
  simpa [totalUnit, oppositeTotalPositiveFan, cellUnit] using
    (K.oppositeTotalPositiveFanIsLimit negative_cells 0).fac
      (Fan.mk A (fun p : ℕ => cellUnit (0 - (p : ℤ)) (p : ℤ))) (Discrete.mk 1)

private theorem totalUnit_reader : totalUnit ≫ totalDegreeReader = 𝟙 A := by
  rw [totalDegreeReader, ← Category.assoc, totalUnit_projection, Iso.inv_hom_id]

private def tailUnit : A ⟶ P.X 0 :=
  (K.dualResolutionTailDegreeFanIsLimit 1 0).lift
    (Fan.mk A (fun m : ℕ => cellUnit (0 - (1 + (m : ℤ))) (1 + (m : ℤ))))

private theorem tailUnit_projection :
    tailUnit ≫ K.dualResolutionTailDegreeProjection 1 (-1) 1 0 (by omega) = cellIso.inv := by
  simpa [tailUnit, dualResolutionTailDegreeFan, cellUnit] using
    (K.dualResolutionTailDegreeFanIsLimit 1 0).fac
      (Fan.mk A (fun m : ℕ => cellUnit (0 - (1 + (m : ℤ))) (1 + (m : ℤ))))
        (Discrete.mk 0)

private def tailDegreeReader : P.X 0 ⟶ A :=
  (K.dualResolutionTailInclusion 1).f 0 ≫ totalDegreeReader

private theorem tailUnit_reader : tailUnit ≫ tailDegreeReader = 𝟙 A := by
  simp only [tailDegreeReader, totalDegreeReader, Category.assoc]
  rw [K.dualResolutionTailInclusion_projection, ← Category.assoc,
    tailUnit_projection, Iso.inv_hom_id]

private theorem cycle_single_reader
    (S : CochainComplex C ℤ) (hd : ∀ i j : ℤ, S.d i j = 0) (i : ℤ)
    (u : A ⟶ S.X i) (v : S.X i ⟶ A) (huv : u ≫ v = 𝟙 A) :
    (S.liftCycles u (up.next i) rfl (by rw [hd]; exact comp_zero) ≫ S.homologyπ i) ≫
        homologyMap (mkHomToSingle v (fun j _ => by rw [hd]; exact zero_comp)) i ≫
          (pointHomology i).hom = 𝟙 A := by
  let g : point i ⟶ S := mkHomFromSingle u (fun j _ => by rw [hd]; exact comp_zero)
  let f : S ⟶ point i := mkHomToSingle v (fun j _ => by rw [hd]; exact zero_comp)
  have hgf : g ≫ f = 𝟙 (point i) := by
    apply from_single_hom_ext
    simpa only [g, f, comp_f, mkHomFromSingle_f, mkHomToSingle_f, Category.assoc,
      Category.id_comp, Category.comp_id, Iso.hom_inv_id] using
      congrArg (fun t => (singleObjXSelf up i A).hom ≫ t ≫ (singleObjXSelf up i A).inv) huv
  let c := S.liftCycles u (up.next i) rfl (by rw [hd]; exact comp_zero)
  have hc : (singleObjCyclesSelfIso up i A).inv ≫ cyclesMap g i = c := by
    apply (cancel_mono (S.iCycles i)).1
    simp only [c, Category.assoc, cyclesMap_i, singleObjCyclesSelfIso_inv_iCycles_assoc,
      g, mkHomFromSingle_f, Iso.inv_hom_id_assoc, liftCycles_i]
  have hclass : (pointHomology i).inv ≫ homologyMap g i = c ≫ S.homologyπ i := by
    rw [← singleObjCyclesSelfIso_inv_homologyπ, Category.assoc,
      homologyπ_naturality, ← Category.assoc, hc]
  have hr := congrArg
    (fun t => (pointHomology i).inv ≫ homologyMap t i ≫ (pointHomology i).hom) hgf
  simp only [Category.assoc, homologyMap_comp, homologyMap_id,
    Category.id_comp, Category.comp_id, Iso.inv_hom_id] at hr
  have hh := congrArg (fun t => t ≫ homologyMap f i ≫ (pointHomology i).hom) hclass
  simp only [Category.assoc] at hh
  simpa only [f, c, Category.assoc] using hh.symm.trans hr

private def totalClass : A ⟶ T.homology 0 :=
  T.liftCycles totalUnit (up.next 0) rfl (by rw [total_d_zero]; exact comp_zero) ≫ T.homologyπ 0

private def totalReader : T.homology 0 ⟶ A :=
  homologyMap (mkHomToSingle totalDegreeReader
    (fun n _ => by rw [total_d_zero]; exact zero_comp)) 0 ≫ (pointHomology 0).hom

private theorem totalClass_reader : totalClass ≫ totalReader = 𝟙 A :=
  cycle_single_reader T total_d_zero 0 totalUnit totalDegreeReader totalUnit_reader

private def tailCycle : A ⟶ P.cycles 0 :=
  P.liftCycles tailUnit (up.next 0) rfl (by rw [tail_d_zero]; exact comp_zero)

private def tailClass : A ⟶ P.homology 0 := tailCycle ≫ P.homologyπ 0

private def layerClass : A ⟶ L.homology 0 :=
  tailClass ≫ homologyMap (cokernel.π (K.dualResolutionTailMap 1 2 (by omega))) 0

private abbrev E1 := (K.dualResolutionTailSpectralSequence.page 1).X (1, -1)
private def firstClass : A ⟶ E1 := layerClass ≫ (finiteStageFirstLayerIso K 1 (-1)).inv
private def unitFirst : E1 := firstClass (1 : ZMod 3)


private def tailReaderComplex : P ⟶ point 0 :=
  mkHomToSingle tailDegreeReader (fun n _ => by rw [tail_d_zero]; exact zero_comp)

private def tailReader : P.homology 0 ⟶ A := homologyMap tailReaderComplex 0 ≫ (pointHomology 0).hom

private theorem tailClass_reader : tailClass ≫ tailReader = 𝟙 A :=
  cycle_single_reader P tail_d_zero 0 tailUnit tailDegreeReader tailUnit_reader

private theorem nextTail_zero : IsZero (K.dualResolutionTail 2) := by
  rw [IsZero.iff_id_eq_zero]
  apply HomologicalComplex.hom_ext
  intro n
  apply K.dualResolutionTailDegree_hom_ext 2 n
  intro q r h
  by_cases hr : r < 2
  · rw [K.dualResolutionTailDegreeProjection_eq_zero 2 q r n h hr]
    simp only [comp_zero]
  · exact (cell_zero_resolution q r (by omega)).unop.eq_of_tgt _ _

private def layerReaderComplex : L ⟶ point 0 :=
  cokernel.desc (K.dualResolutionTailMap 1 2 (by omega)) tailReaderComplex
    (nextTail_zero.eq_of_src _ _)

private def layerReader : L.homology 0 ⟶ A := homologyMap layerReaderComplex 0 ≫ (pointHomology 0).hom

private theorem layerClass_reader : layerClass ≫ layerReader = 𝟙 A := by
  simp only [layerClass, layerReader, Category.assoc]
  rw [← homologyMap_comp_assoc, layerReaderComplex, cokernel.π_desc]
  exact tailClass_reader

private def firstLayerReader : E1 ⟶ A := (finiteStageFirstLayerIso K 1 (-1)).hom ≫ layerReader

private theorem firstClass_layerReader : firstClass ≫ firstLayerReader = 𝟙 A := by
  simp only [firstClass, firstLayerReader, Category.assoc, Iso.inv_hom_id_assoc]
  exact layerClass_reader

private def rowCycle : A ⟶ R.cycles (-1) :=
  R.liftCycles cellIso.inv (up.next (-1)) rfl (by rw [row_d_zero]; exact comp_zero)

private def rowReader : R.homology (-1) ⟶ A :=
  homologyMap (mkHomToSingle cellIso.hom (fun n _ => by rw [row_d_zero]; exact zero_comp)) (-1) ≫
    (pointHomology (-1)).hom

private theorem rowCycle_reader : (rowCycle ≫ R.homologyπ (-1)) ≫ rowReader = 𝟙 A :=
  cycle_single_reader R row_d_zero (-1) cellIso.inv cellIso.hom cellIso.inv_hom_id

private abbrev translate := (ComplexShape.integerDownTranslateEmbedding 1).op

private def translatedCyclesIso : (K.resolutionLayerTranslatedRow 1).unop.cycles 0 ≅
    R.cycles (-1) :=
  R.restrictionCyclesIso translate 0 1 (CochainComplex.next ℤ 0) rfl rfl
    (by rw [CochainComplex.next]; norm_num)

private def rowLiftedCycle : A ⟶ R.cycles (-1) :=
  tailCycle ≫ cyclesMap (cokernel.π (K.dualResolutionTailMap 1 2 (by omega))) 0 ≫
    cyclesMap (quotientTranslatedIso K 1).hom 0 ≫ translatedCyclesIso.hom

private theorem rowLiftedCycle_i : rowLiftedCycle ≫ R.iCycles (-1) = cellIso.inv := by
  simp only [rowLiftedCycle, tailCycle, Category.assoc]
  rw [translatedCyclesIso, restrictionCyclesIso_hom_iCycles]
  simp only [restrictionXIso, eqToIso_refl, Iso.refl_hom, Category.comp_id]
  rw [cyclesMap_i_assoc, cyclesMap_i_assoc, liftCycles_i_assoc,
    quotientTranslated_projection K 1 0]
  exact tailUnit_projection

private theorem rowLiftedCycle_eq : rowLiftedCycle = rowCycle := by
  apply (cancel_mono (R.iCycles (-1))).1
  rw [rowLiftedCycle_i, rowCycle, liftCycles_i]

private theorem firstTerm_row :
    (K.dualResolutionTailE1TermIso 1 (-1)).hom ≫
        (K.dualResolutionRowHomologyTermIso 1 (-1)).inv =
      (finiteStageFirstLayerIso K 1 (-1)).hom ≫
        homologyMap (quotientTranslatedIso K 1).hom 0 ≫
          (K.dualResolutionTranslatedRowHomologyIso 1 0).hom := by
  rw [firstPageTermIso_eq]
  simp only [dualResolutionLayerRowHomologyAtDegreeIso, quotientTranslatedIso,
    Iso.trans_hom, Functor.mapIso_hom, homologyMap_comp, Category.assoc,
    eqToIso_refl, Iso.refl_hom, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

private theorem firstClass_row :
    firstClass ≫ (K.dualResolutionTailE1TermIso 1 (-1)).hom ≫
        (K.dualResolutionRowHomologyTermIso 1 (-1)).inv = rowCycle ≫ R.homologyπ (-1) := by
  rw [firstTerm_row]
  simp only [firstClass, layerClass, tailClass, Category.assoc, Iso.inv_hom_id_assoc]
  rw [homologyπ_naturality_assoc, homologyπ_naturality_assoc]
  have hr : (K.resolutionLayerTranslatedRow 1).unop.homologyπ 0 ≫
      (K.dualResolutionTranslatedRowHomologyIso 1 0).hom =
        translatedCyclesIso.hom ≫ R.homologyπ (-1) :=
    R.homologyπ_restrictionHomologyIso_hom translate (-1) 0 1
      (CochainComplex.prev ℤ 0) (CochainComplex.next ℤ 0) rfl rfl rfl
        (by rw [CochainComplex.prev]; norm_num) (by rw [CochainComplex.next]; norm_num)
  rw [hr]
  simpa only [rowLiftedCycle, Category.assoc] using
    congrArg (fun c => c ≫ R.homologyπ (-1)) rowLiftedCycle_eq

private def identityReader : E1 ⟶ A :=
  (K.dualResolutionTailE1TermIso 1 (-1)).hom ≫
    (K.dualResolutionRowHomologyTermIso 1 (-1)).inv ≫ rowReader

private theorem firstClass_identityReader : firstClass ≫ identityReader = 𝟙 A := by
  calc
    _ = (rowCycle ≫ R.homologyπ (-1)) ≫ rowReader := by
      simpa only [identityReader, Category.assoc] using
        congrArg (fun f => f ≫ rowReader) firstClass_row
    _ = 𝟙 A := rowCycle_reader

private def phaseReader : E1 ⟶ A :=
  (K.dualResolutionTailE1TermIso 1 (-1)).hom ≫
    (B.verticalIntegerSignTwistIso (-1)).hom.f 1 ≫
      (K.dualResolutionRowHomologyTermIso 1 (-1)).inv ≫ rowReader

private theorem phaseReader_eq : phaseReader = (-1 : ℤ) • identityReader := by
  change (K.dualResolutionTailE1TermIso 1 (-1)).hom ≫
    (((1 : ℤ) * (-1)).negOnePow • 𝟙 _) ≫
      (K.dualResolutionRowHomologyTermIso 1 (-1)).inv ≫ rowReader = _
  rw [show ((1 : ℤ) * (-1)).negOnePow = -1 by decide]
  change (K.dualResolutionTailE1TermIso 1 (-1)).hom ≫
    ((-1 : ℤ) • 𝟙 _) ≫ (K.dualResolutionRowHomologyTermIso 1 (-1)).inv ≫ rowReader = _
  simp only [identityReader, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.id_comp, Category.comp_id, Category.assoc]

example : identityReader unitFirst = 1 :=
  congrArg (fun f : A ⟶ A => f (1 : ZMod 3)) firstClass_identityReader

example : firstLayerReader unitFirst = 1 :=
  congrArg (fun f : A ⟶ A => f (1 : ZMod 3)) firstClass_layerReader

private theorem phaseReader_unit : phaseReader unitFirst = 2 := by
  rw [phaseReader_eq]
  change (-1 : ℤ) • (identityReader unitFirst) = (2 : ZMod 3)
  rw [show identityReader unitFirst = 1 from
    congrArg (fun f : A ⟶ A => f (1 : ZMod 3)) firstClass_identityReader]
  norm_num

example : phaseReader unitFirst = 2 := phaseReader_unit

example : unitFirst ≠ 0 := by
  intro h
  have hr := congrArg (fun f : A ⟶ A => f (1 : ZMod 3)) firstClass_identityReader
  change identityReader unitFirst = 1 at hr
  rw [h, map_zero] at hr
  exact (by decide : (0 : ZMod 3) ≠ 1) hr

example : phaseReader ≠ identityReader := by
  intro h
  have hr := congrArg (fun f => f unitFirst) h
  rw [phaseReader_unit] at hr
  have hi := congrArg (fun f : A ⟶ A => f (1 : ZMod 3)) firstClass_identityReader
  change identityReader unitFirst = 1 at hi
  rw [hi] at hr
  exact (by decide : (2 : ZMod 3) ≠ 1) hr

private abbrev H := forget₂ C E
private abbrev KH := H.op.mapBicomplexInt K
private abbrev HC := H.mapHomologicalComplex up
private instance : KH.HasTotal down := hasTotal_map_of_finiteColumns K H negative_cells 2 upper_cells
private abbrev BT := (KH.flip.verticalHomologyComplexOfShapes (-1)).unop
private abbrev firstTargetIso := finiteColumnFirstPageLayerTargetIso K H negative_cells 2 upper_cells 1 (-1)
private abbrev horizontalTargetIso := mapUnopHorizontalHomologyIso K H (-1)
private abbrev E1T := (KH.dualResolutionTailSpectralSequence.page 1).X (1, -1)

private theorem firstTerm_target :
    firstTargetIso.hom ≫ (KH.dualResolutionTailE1TermIso 1 (-1)).hom =
      H.map (K.dualResolutionTailE1TermIso 1 (-1)).hom ≫ horizontalTargetIso.hom.f 1 := by
  have hp := finiteColumnFirstPageLayerTargetIso_row_prefix K H negative_cells 2 upper_cells 1 (-1)
  have hu := mapUnopHorizontalHomologyIso_row K H (-1) 1
  have hr := congrArg (fun f => f ≫ (KH.dualResolutionRowHomologyTermIso 1 (-1)).hom) hp
  simp only [dualResolutionRowHomologyTermIso, Category.assoc] at hr
  rw [← hu] at hr
  simpa only [firstPageTermIso_eq, dualResolutionLayerRowHomologyAtDegreeIso,
    quotientTranslatedIso, Iso.trans_hom, Functor.mapIso_hom, homologyMap_comp,
    Functor.map_comp, dualResolutionRowHomologyTermIso, eqToIso_refl, Iso.refl_hom,
    Category.id_comp, Category.comp_id, Category.assoc] using hr.symm

private def targetClass : H.obj A ⟶ E1T := H.map firstClass ≫ firstTargetIso.hom

private def unitTarget : E1T := targetClass (1 : ZMod 3)

private def targetIdentityReader : E1T ⟶ H.obj A :=
  (KH.dualResolutionTailE1TermIso 1 (-1)).hom ≫ horizontalTargetIso.inv.f 1 ≫
    H.map ((K.dualResolutionRowHomologyTermIso 1 (-1)).inv ≫ rowReader)

private theorem targetIdentityReader_square :
    firstTargetIso.hom ≫ targetIdentityReader = H.map identityReader := by
  have hh : horizontalTargetIso.hom.f 1 ≫ horizontalTargetIso.inv.f 1 = 𝟙 _ :=
    (HomologicalComplex.Hom.isoApp horizontalTargetIso 1).hom_inv_id
  have hh' : horizontalTargetIso.hom.f 1 ≫ horizontalTargetIso.inv.f 1 ≫
      H.map ((K.dualResolutionRowHomologyTermIso 1 (-1)).inv ≫ rowReader) =
        H.map ((K.dualResolutionRowHomologyTermIso 1 (-1)).inv ≫ rowReader) := by
    rw [← Category.assoc, hh, Category.id_comp]
  calc
    _ = (H.map (K.dualResolutionTailE1TermIso 1 (-1)).hom ≫ horizontalTargetIso.hom.f 1) ≫
        horizontalTargetIso.inv.f 1 ≫
          H.map ((K.dualResolutionRowHomologyTermIso 1 (-1)).inv ≫ rowReader) := by
      simpa only [targetIdentityReader, Category.assoc] using
        congrArg (fun f => f ≫ horizontalTargetIso.inv.f 1 ≫
          H.map ((K.dualResolutionRowHomologyTermIso 1 (-1)).inv ≫ rowReader)) firstTerm_target
    _ = H.map (K.dualResolutionTailE1TermIso 1 (-1)).hom ≫
        H.map ((K.dualResolutionRowHomologyTermIso 1 (-1)).inv ≫ rowReader) := by
      simpa only [Category.assoc] using
        congrArg (fun f => H.map (K.dualResolutionTailE1TermIso 1 (-1)).hom ≫ f) hh'
    _ = _ := by simp only [identityReader, Functor.map_comp, Category.assoc]

private theorem targetClass_identityReader : targetClass ≫ targetIdentityReader = 𝟙 (H.obj A) := by
  simp only [targetClass, Category.assoc]
  rw [targetIdentityReader_square, ← Functor.map_comp, firstClass_identityReader, Functor.map_id]

private def targetPhaseReader : E1T ⟶ H.obj A :=
  (KH.dualResolutionTailE1TermIso 1 (-1)).hom ≫
    (BT.verticalIntegerSignTwistIso (-1)).hom.f 1 ≫ horizontalTargetIso.inv.f 1 ≫
      H.map ((K.dualResolutionRowHomologyTermIso 1 (-1)).inv ≫ rowReader)

private theorem targetPhaseReader_eq : targetPhaseReader = (-1 : ℤ) • targetIdentityReader := by
  change (KH.dualResolutionTailE1TermIso 1 (-1)).hom ≫
    (((1 : ℤ) * (-1)).negOnePow • 𝟙 _) ≫ horizontalTargetIso.inv.f 1 ≫
      H.map ((K.dualResolutionRowHomologyTermIso 1 (-1)).inv ≫ rowReader) = _
  rw [show ((1 : ℤ) * (-1)).negOnePow = -1 by decide]
  change (KH.dualResolutionTailE1TermIso 1 (-1)).hom ≫ ((-1 : ℤ) • 𝟙 _) ≫
    horizontalTargetIso.inv.f 1 ≫
      H.map ((K.dualResolutionRowHomologyTermIso 1 (-1)).inv ≫ rowReader) = _
  simp only [targetIdentityReader, Preadditive.comp_zsmul, Preadditive.zsmul_comp,
    Category.id_comp, Category.comp_id, Category.assoc]

private theorem targetPhaseReader_square :
    firstTargetIso.hom ≫ targetPhaseReader = H.map phaseReader := by
  rw [targetPhaseReader_eq, Preadditive.comp_zsmul, targetIdentityReader_square,
    phaseReader_eq, Functor.map_zsmul]

private theorem targetIdentityReader_unit : targetIdentityReader unitTarget = 1 :=
  congrArg (fun f : H.obj A ⟶ H.obj A => f (1 : ZMod 3)) targetClass_identityReader

private theorem targetPhaseReader_unit : targetPhaseReader unitTarget = 2 := by
  rw [targetPhaseReader_eq]
  change (-1 : ℤ) • (targetIdentityReader unitTarget) = (2 : ZMod 3)
  rw [targetIdentityReader_unit]
  norm_num

example : targetIdentityReader unitTarget = 1 := targetIdentityReader_unit
example : targetPhaseReader unitTarget = 2 := targetPhaseReader_unit

example : targetClass ≫ targetPhaseReader = H.map (firstClass ≫ phaseReader) := by
  simp only [targetClass, Category.assoc]
  rw [targetPhaseReader_square, Functor.map_comp]

example : unitTarget ≠ 0 := by
  intro h
  have hr := targetIdentityReader_unit
  rw [h, map_zero] at hr
  exact (by decide : (0 : ZMod 3) ≠ 1) hr

example : targetPhaseReader ≠ targetIdentityReader := by
  intro h
  have hr := congrArg (fun f => f unitTarget) h
  rw [targetPhaseReader_unit, targetIdentityReader_unit] at hr
  exact (by decide : (2 : ZMod 3) ≠ 1) hr

example : targetPhaseReader ≠ 0 := by
  intro h
  have hr := targetPhaseReader_unit
  rw [h] at hr
  change (0 : ZMod 3) = 2 at hr
  exact (by decide : (0 : ZMod 3) ≠ 2) hr

example : totalReader (totalClass (1 : ZMod 3)) = 1 :=
  congrArg (fun f : A ⟶ A => f (1 : ZMod 3)) totalClass_reader

example : tailReader (tailClass (1 : ZMod 3)) = 1 :=
  congrArg (fun f : A ⟶ A => f (1 : ZMod 3)) tailClass_reader

example : layerReader (layerClass (1 : ZMod 3)) = 1 :=
  congrArg (fun f : A ⟶ A => f (1 : ZMod 3)) layerClass_reader

end
end MathlibExtTest.FiniteColumnSparseZModThreeTargetTests
