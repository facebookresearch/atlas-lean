/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Tactic.NormNum
import MathlibExt.Algebra.Homology.FirstQuadrantFirstPage
import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltrationSpectralNaturality
import MathlibExt.Algebra.Homology.FirstQuadrantCompleteFiltrationRestrictionHomology
meta import Lean.Elab.Tactic.Omega

/-!
# A nonzero interval class and its complete-to-finite restriction

The bicomplex has only one nonzero cell, namely ℚ at (0,0). Its doubling
endomorphism sends the independently formed interval class of 1 to that of 2.
Both classes are detected in the actual interval-cone homology. The cut-zero
restriction comparison and inclusion into total homology retain those values.

Inputs are coproduct inclusions followed by kernel lifts and homology
projections, with the native chain-to-cochain degree identification. Neither
tested spectral/restriction comparison chooses an input class.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂
open scoped ZeroObject

namespace HomologicalComplex₂

private abbrev canonicalCompletedStage {D : Type*} [Category* D] [Preadditive D] [HasZeroObject
  D] [HasFiniteCoproducts D]
    (K : HomologicalComplex₂ D (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (i : EInt) :=
      K.partialTotalEIntFiltration.obj i

end HomologicalComplex₂

namespace FirstQuadrantRestrictionClassTests

private abbrev C := ModuleCat.{0} ℚ
private abbrev Q := ModuleCat.of ℚ ℚ

private abbrev cells : ℕ → C
  | 0 => Q
  | _ + 1 => 0

private abbrev row : ChainComplex C ℕ :=
  ChainComplex.of cells (fun _ => 0) (by intro n; simp)

private abbrev rows : ℕ → ChainComplex C ℕ
  | 0 => row
  | _ + 1 => 0

private abbrev K : HomologicalComplex₂ C (ComplexShape.down ℕ)
    (ComplexShape.down ℕ) :=
  ChainComplex.of rows (fun _ => 0) (by intro n; simp)

private def double : K ⟶ K := (2 : ℕ) • 𝟙 K
private def doubleQ : Q ⟶ Q := (2 : ℕ) • 𝟙 Q

private lemma double_cell : (double.f 0).f 0 = doubleQ := by
  simp [double, doubleQ, two_nsmul]

private lemma doubleQ_one : doubleQ.hom (1 : ℚ) = 2 := by
  norm_num [doubleQ, two_nsmul]

private lemma cell_isZero (p q : ℕ) (h : p + q ≠ 0) : IsZero ((K.X p).X q) := by
  cases p with
  | zero =>
    cases q with
    | zero => exact False.elim (h rfl)
    | succ q =>
      change IsZero (0 : C)
      exact isZero_zero C
  | succ p =>
    change IsZero (((0 : ChainComplex C ℕ)).X q)
    exact (HomologicalComplex.eval C (ComplexShape.down ℕ) q).map_isZero
      (isZero_zero _)

private abbrev T := K.total (ComplexShape.down ℕ)
private abbrev F := canonicalCompletedStage K ((0 : ℤ) : EInt)
private abbrev inclusion := partialTotalEIntFiltrationι K ((0 : ℤ) : EInt)

private lemma total_d10 : T.d 1 0 = 0 := by
  apply Sigma.hom_ext
  intro pq
  have hpq := pq.property
  change pq.val.1 + pq.val.2 = 1 at hpq
  exact (cell_isZero pq.val.1 pq.val.2 (by omega)).eq_of_src _ _

private lemma filtered_d10 : F.d 1 0 = 0 := by
  apply (cancel_mono (inclusion.f 0)).1
  rw [← inclusion.comm 1 0, total_d10, comp_zero, zero_comp]

private def totalInput : Q ⟶ T.X 0 :=
  K.ιTotal (ComplexShape.down ℕ) 0 0 0 rfl

private def totalRecover : T.X 0 ⟶ Q :=
  K.totalDesc (fun p q h => by
    change p + q = 0 at h
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst p
    subst q
    exact 𝟙 Q)

private lemma totalInput_recover : totalInput ≫ totalRecover = 𝟙 Q := by
  exact K.ι_totalDesc _ 0 0 rfl

private def filteredInput : Q ⟶ F.X 0 :=
  K.partialTotalComponent 0 (0 : Fin 1) 0 0 rfl ≫
    (K.partialTotalEIntFiltrationObjIso 0).inv.f 0

private lemma filteredInput_toTotal : filteredInput ≫ inclusion.f 0 = totalInput := by
  have hi := HomologicalComplex.congr_hom
    (K.partialTotalEIntFiltrationObjIso_inv_comp_toTop 0) 0
  simp only [HomologicalComplex.comp_f] at hi
  have htop : (eqToIso K.partialTotalEIntFiltration_obj_top).hom = 𝟙 T := rfl
  dsimp only [inclusion, partialTotalEIntFiltrationι]
  erw [htop, Category.comp_id]
  change K.partialTotalComponent 0 (0 : Fin 1) 0 0 rfl ≫
      (K.partialTotalEIntFiltrationObjIso 0).inv.f 0 ≫
      (K.partialTotalEIntFiltration.map
        (homOfLE (show ((0 : ℤ) : EInt) ≤ ⊤ by simp))).f 0 = totalInput
  rw [Category.assoc, hi, K.partialTotalComponent_comp_partialTotalι]

private abbrev totalDouble := total.map double (ComplexShape.down ℕ)
private abbrev filteredDouble :=
  horizontalCompleteFilteredTotalComplexMapOfBicomplex double ((0 : ℤ) : EInt)

private lemma totalInput_double : totalInput ≫ totalDouble.f 0 = doubleQ ≫ totalInput := by
  simpa only [totalInput, totalDouble, double_cell] using
    (HomologicalComplex₂.ιTotal_map (K := K) (L := K) (φ := double)
      (c₁₂ := ComplexShape.down ℕ) 0 0 0 rfl)

private lemma filteredInput_double :
    filteredInput ≫ filteredDouble.f 0 = doubleQ ≫ filteredInput := by
  have : IsIso (inclusion.f 0) :=
    partialTotalEIntFiltrationι_f_isIso_of_nonneg K 0 (by decide) 0 (by decide)
  apply (cancel_mono (inclusion.f 0)).1
  have h := congrArg (fun f : F ⟶ T => f.f 0)
    (horizontalCompleteFilteredTotalComplexMapOfBicomplex_toTotal
      double ((0 : ℤ) : EInt))
  simp only [HomologicalComplex.comp_f] at h
  calc
    (filteredInput ≫ filteredDouble.f 0) ≫ inclusion.f 0 =
        filteredInput ≫ (inclusion.f 0 ≫ totalDouble.f 0) := by
          rw [Category.assoc, h]
    _ = totalInput ≫ totalDouble.f 0 := by rw [← Category.assoc, filteredInput_toTotal]
    _ = doubleQ ≫ totalInput := totalInput_double
    _ = (doubleQ ≫ filteredInput) ≫ inclusion.f 0 := by
      rw [Category.assoc, filteredInput_toTotal]

private def rawClass (S : ShortComplex C) (j : Q ⟶ S.X₂) (hj : j ≫ S.g = 0) :
    Q ⟶ S.homology :=
  S.liftCycles j hj ≫ S.homologyπ

private def coordinate (S : ShortComplex C) (v : S.X₂ ⟶ Q) (hf : S.f = 0) :
    S.homology ⟶ Q :=
  S.descHomology (S.iCycles ≫ v) (by
    rw [← Category.assoc, S.toCycles_i, hf, zero_comp])

private lemma rawClass_coordinate (S : ShortComplex C) (j : Q ⟶ S.X₂)
    (hj : j ≫ S.g = 0) (v : S.X₂ ⟶ Q) (hf : S.f = 0) :
    rawClass S j hj ≫ coordinate S v hf = j ≫ v := by
  dsimp only [rawClass, coordinate]
  rw [Category.assoc, ShortComplex.π_descHomology, ← Category.assoc,
    ShortComplex.liftCycles_i]

private lemma rawClass_map {S S' : ShortComplex C} (φ : S ⟶ S')
    (j : Q ⟶ S.X₂) (hj : j ≫ S.g = 0)
    (j' : Q ⟶ S'.X₂) (hj' : j' ≫ S'.g = 0) (h : j ≫ φ.τ₂ = j') :
    rawClass S j hj ≫ ShortComplex.homologyMap φ = rawClass S' j' hj' := by
  dsimp only [rawClass]
  rw [Category.assoc, ShortComplex.homologyπ_naturality, ← Category.assoc,
    ShortComplex.liftCycles_comp_cyclesMap]
  simp only [h]

private lemma rawClass_precomp (S : ShortComplex C) (j : Q ⟶ S.X₂)
    (hj : j ≫ S.g = 0) (a : Q ⟶ Q) :
    rawClass S (a ≫ j) (by rw [Category.assoc, hj, comp_zero]) = a ≫ rawClass S j hj := by
  simpa only [rawClass, Category.assoc] using
    congrArg (fun f => f ≫ S.homologyπ) (S.comp_liftCycles j hj a).symm

private lemma filtered_cycle : filteredInput ≫ (F.sc 0).g = 0 := by
  change filteredInput ≫ F.dFrom 0 = 0
  rw [F.dFrom_eq_zero (by
    change ¬ ((ComplexShape.down ℕ).next 0 + 1 = 0)
    omega), comp_zero]

private lemma total_cycle : totalInput ≫ (T.sc 0).g = 0 := by
  change totalInput ≫ T.dFrom 0 = 0
  rw [T.dFrom_eq_zero (by
    change ¬ ((ComplexShape.down ℕ).next 0 + 1 = 0)
    omega), comp_zero]

private def filteredClass : Q ⟶ F.homology 0 :=
  rawClass (F.sc 0) filteredInput filtered_cycle
private def totalClass : Q ⟶ T.homology 0 := rawClass (T.sc 0) totalInput total_cycle
private def totalCoordinate : T.homology 0 ⟶ Q :=
  coordinate (T.sc 0) totalRecover (by
    change T.dTo 0 = 0
    rw [T.dTo_eq (show (ComplexShape.down ℕ).Rel 1 0 from rfl), total_d10, comp_zero])

private lemma totalClass_coordinate : totalClass ≫ totalCoordinate = 𝟙 Q := by
  dsimp only [totalClass, totalCoordinate]
  rw [rawClass_coordinate, totalInput_recover]

private lemma filteredClass_toTotal :
    filteredClass ≫ HomologicalComplex.homologyMap inclusion 0 = totalClass := by
  exact rawClass_map
    ((HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) 0).map inclusion)
    filteredInput filtered_cycle totalInput total_cycle filteredInput_toTotal

private lemma filteredClass_double :
    filteredClass ≫ HomologicalComplex.homologyMap filteredDouble 0 = doubleQ ≫ filteredClass := by
  calc
    _ = rawClass (F.sc 0) (doubleQ ≫ filteredInput)
        (by rw [Category.assoc, filtered_cycle, comp_zero]) :=
      rawClass_map
        ((HomologicalComplex.shortComplexFunctor C (ComplexShape.down ℕ) 0).map filteredDouble)
        _ filtered_cycle _ _ filteredInput_double
    _ = _ := rawClass_precomp _ _ _ _

private def restriction : F.homology 0 ⟶ (partialTotal K 0).homology 0 :=
  ((horizontalCompleteTotalFiltrationNatRestrictionHomologyNatIso (C := C) 0).hom.app K).app 0
private def finiteToTotal : (partialTotal K 0).homology 0 ⟶ T.homology 0 :=
  ((horizontalTotalFiltrationHomologyDiagramToTotal (C := C) 0).app K).app 0

private lemma restriction_toTotal :
    restriction ≫ finiteToTotal = HomologicalComplex.homologyMap inclusion 0 := by
  dsimp only [restriction, finiteToTotal]
  erw [horizontalCompleteTotalFiltrationNatRestrictionHomologyNatIso_hom_app_app,
    horizontalTotalFiltrationHomologyDiagramToTotal_app_app,
    ← HomologicalComplex.homologyMap_comp,
    horizontalCompleteFilteredTotalComplexFiniteIso_hom_toTotal]
  simp only [inclusion, Int.natCast_zero]

private lemma restriction_coordinate :
    ((filteredClass ≫ restriction) ≫ finiteToTotal) ≫ totalCoordinate = 𝟙 Q := by
  rw [Category.assoc filteredClass restriction finiteToTotal, restriction_toTotal,
    filteredClass_toTotal, totalClass_coordinate]

example : totalCoordinate.hom
    ((restriction ≫ finiteToTotal).hom (filteredClass.hom (1 : ℚ))) = 1 := by
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) restriction_coordinate
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using h

example : totalCoordinate.hom
    ((restriction ≫ finiteToTotal).hom (filteredClass.hom (2 : ℚ))) = 2 := by
  have h := congrArg (fun f : Q ⟶ Q => f.hom (2 : ℚ)) restriction_coordinate
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using h

example : (HomologicalComplex.homologyMap filteredDouble 0).hom
    (filteredClass.hom (1 : ℚ)) = filteredClass.hom (2 : ℚ) := by
  have h := congrArg (fun f : Q ⟶ F.homology 0 => f.hom (1 : ℚ)) filteredClass_double
  norm_num [ModuleCat.hom_comp, LinearMap.comp_apply, doubleQ, two_nsmul] at h
  have htwo : (2 : ℚ) = 1 + 1 := by norm_num
  simpa only [htwo, map_add] using h

example : totalCoordinate.hom ((restriction ≫ finiteToTotal).hom
    ((HomologicalComplex.homologyMap filteredDouble 0).hom
      (filteredClass.hom (1 : ℚ)))) = 2 := by
  have hd := congrArg (fun f : Q ⟶ F.homology 0 => f.hom (1 : ℚ)) filteredClass_double
  have hd' : (HomologicalComplex.homologyMap filteredDouble 0).hom
      (filteredClass.hom (1 : ℚ)) = filteredClass.hom (2 : ℚ) := by
    norm_num [ModuleCat.hom_comp, LinearMap.comp_apply, doubleQ, two_nsmul] at hd
    have htwo : (2 : ℚ) = 1 + 1 := by norm_num
    simpa only [htwo, map_add] using hd
  rw [hd']
  have h := congrArg (fun f : Q ⟶ Q => f.hom (2 : ℚ)) restriction_coordinate
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using h

example : filteredClass.hom (1 : ℚ) ≠ 0 := by
  intro hzero
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) restriction_coordinate
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hzero, map_zero,
    ModuleCat.hom_id, LinearMap.id_apply] at h
  exact one_ne_zero h.symm

private abbrev diagram := horizontalCompleteFiltrationCochainDiagram K
private abbrev A := diagram.obj ((-1 : ℤ) : EInt)
private abbrev B := diagram.obj ((0 : ℤ) : EInt)
private abbrev alpha : A ⟶ B := diagram.map (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide))
private abbrev interval : ComposableArrows EInt 1 :=
  ComposableArrows.mk₁ (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide))
private abbrev cone := CochainComplex.mappingCone alpha

private def extendZero : B.X 0 ≅ F.X 0 :=
  F.extendXIso ComplexShape.embeddingDownNat (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)
private def cochainInput : Q ⟶ B.X 0 := filteredInput ≫ extendZero.inv
private def cochainRecover : B.X 0 ⟶ Q := extendZero.hom ≫ inclusion.f 0 ≫ totalRecover

private lemma cochainInput_recover : cochainInput ≫ cochainRecover = 𝟙 Q := by
  simp only [cochainInput, cochainRecover, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, filteredInput_toTotal, totalInput_recover]

private lemma cochain_d01 : B.d 0 1 = 0 := by
  exact F.extend_d_from_eq_zero ComplexShape.embeddingDownNat 0 1 0 rfl (by
    change ¬ ((ComplexShape.down ℕ).next 0 + 1 = 0)
    omega)

private lemma cochain_dneg : B.d (-1) 0 = 0 := by
  change (F.extend ComplexShape.embeddingDownNat).d (-1) 0 = 0
  rw [F.extend_d_eq ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)
    (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl), filtered_d10,
    zero_comp, comp_zero]

private def coneInput : Q ⟶ cone.X 0 := cochainInput ≫ (CochainComplex.mappingCone.inr alpha).f 0
private def coneRecover : cone.X 0 ⟶ Q :=
  (CochainComplex.mappingCone.snd alpha).v 0 0 (by decide) ≫ cochainRecover

private lemma coneInput_recover : coneInput ≫ coneRecover = 𝟙 Q := by
  dsimp only [coneInput, coneRecover]
  rw [Category.assoc, CochainComplex.mappingCone.inr_f_snd_v_assoc, cochainInput_recover]

private lemma cone_cycle : coneInput ≫ (cone.sc 0).g = 0 := by
  have h : coneInput ≫ cone.d 0 1 = 0 := by
    dsimp only [coneInput]
    rw [Category.assoc, CochainComplex.mappingCone.inr_f_d, cochain_d01, zero_comp, comp_zero]
  change coneInput ≫ cone.dFrom 0 = 0
  rw [cone.dFrom_eq (show (ComplexShape.up ℤ).Rel 0 1 from rfl),
    ← Category.assoc, h, zero_comp]

private lemma cone_boundary_zero : (cone.sc 0).f = 0 := by
  have h : cone.d (-1) 0 = 0 := by
    apply CochainComplex.mappingCone.ext_from alpha 0 (-1) (by decide)
    · have hA := horizontalCompleteFiltrationCochainDiagram_obj_isZero_of_neg
        K (-1) (by decide)
      exact ((HomologicalComplex.eval C (ComplexShape.up ℤ) 0).map_isZero hA).eq_of_src _ _
    · rw [CochainComplex.mappingCone.inr_f_d, cochain_dneg, zero_comp, comp_zero]
  change cone.dTo 0 = 0
  rw [cone.dTo_eq (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl), h, comp_zero]

private def intervalClass : Q ⟶ cone.homology 0 :=
  rawClass (cone.sc 0) coneInput cone_cycle
private def intervalCoordinate : cone.homology 0 ⟶ Q :=
  coordinate (cone.sc 0) coneRecover cone_boundary_zero

private lemma intervalClass_coordinate : intervalClass ≫ intervalCoordinate = 𝟙 Q := by
  dsimp only [intervalClass, intervalCoordinate]
  rw [rawClass_coordinate, coneInput_recover]

private abbrev eta := horizontalCompleteFiltrationCochainDiagramNatTrans double
private def coneDouble : cone ⟶ cone :=
  (horizontalCompleteFiltrationMappingConeNatTrans double).app interval

private lemma cochainInput_double :
    cochainInput ≫ (eta.app ((0 : ℤ) : EInt)).f 0 = doubleQ ≫ cochainInput := by
  rw [horizontalCompleteFiltrationCochainDiagramNatTrans_app]
  rw [HomologicalComplex.extendMap_f _ ComplexShape.embeddingDownNat
    (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)]
  change (filteredInput ≫ extendZero.inv) ≫
    (extendZero.hom ≫ filteredDouble.f 0 ≫ extendZero.inv) =
      doubleQ ≫ (filteredInput ≫ extendZero.inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, filteredInput_double, Category.assoc]

private lemma coneInput_double : coneInput ≫ coneDouble.f 0 = doubleQ ≫ coneInput := by
  have h : CochainComplex.mappingCone.inr alpha ≫ coneDouble =
      eta.app ((0 : ℤ) : EInt) ≫ CochainComplex.mappingCone.inr alpha := by
    dsimp only [coneDouble]
    rw [horizontalCompleteFiltrationMappingConeNatTrans_app]
    change CochainComplex.mappingCone.inr alpha ≫
      CochainComplex.mappingCone.map alpha alpha
        (eta.app ((-1 : ℤ) : EInt)) (eta.app ((0 : ℤ) : EInt))
        (eta.naturality (interval.map' 0 1)) = _
    simp only [CochainComplex.mappingCone.map, CochainComplex.mappingCone.inr_desc]
  have h0 := congrArg (fun f : B ⟶ cone => f.f 0) h
  simp only [HomologicalComplex.comp_f] at h0
  dsimp only [coneInput]
  rw [Category.assoc, h0, ← Category.assoc, cochainInput_double, Category.assoc]

private lemma intervalClass_double :
    intervalClass ≫ HomologicalComplex.homologyMap coneDouble 0 = doubleQ ≫ intervalClass := by
  calc
    _ = rawClass (cone.sc 0) (doubleQ ≫ coneInput)
        (by rw [Category.assoc, cone_cycle, comp_zero]) :=
      rawClass_map
        ((HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) 0).map coneDouble)
        _ cone_cycle _ _ coneInput_double
    _ = _ := rawClass_precomp _ _ _ _

example : intervalCoordinate.hom (intervalClass.hom (1 : ℚ)) = 1 := by
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) intervalClass_coordinate
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] using h

private def relativeHomologyIso :
    horizontalFirstPageRelativeHomology (C := C) K 0 0 ≅ cone.homology 0 := by
  change ((HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
    HomotopyCategory.homologyFunctor C (ComplexShape.up ℤ) 0).obj cone) ≅ cone.homology 0
  exact (HomotopyCategory.homologyFunctorFactors C (ComplexShape.up ℤ) 0).app cone

example : (horizontalFirstPageRelativeHomology (C := C) K 0 0 : C) :=
  relativeHomologyIso.inv.hom (intervalClass.hom (1 : ℚ))

example : intervalCoordinate.hom
    ((HomologicalComplex.homologyMap coneDouble 0).hom (intervalClass.hom (1 : ℚ))) = 2 := by
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ))
    (show (intervalClass ≫ HomologicalComplex.homologyMap coneDouble 0) ≫ intervalCoordinate =
      doubleQ from by rw [intervalClass_double, Category.assoc,
        intervalClass_coordinate, Category.comp_id])
  norm_num [ModuleCat.hom_comp, LinearMap.comp_apply, doubleQ, two_nsmul] at h
  exact h

example : intervalClass.hom (1 : ℚ) ≠ 0 := by
  intro hzero
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ)) intervalClass_coordinate
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hzero, map_zero,
    ModuleCat.hom_id, LinearMap.id_apply] at h
  exact one_ne_zero h.symm

example : (HomologicalComplex.homologyMap coneDouble 0).hom
    (intervalClass.hom (1 : ℚ)) ≠ 0 := by
  intro hzero
  have h := congrArg (fun f : Q ⟶ Q => f.hom (1 : ℚ))
    (show (intervalClass ≫ HomologicalComplex.homologyMap coneDouble 0) ≫ intervalCoordinate =
      doubleQ from by rw [intervalClass_double, Category.assoc,
        intervalClass_coordinate, Category.comp_id])
  norm_num [ModuleCat.hom_comp, LinearMap.comp_apply, hzero, doubleQ, two_nsmul] at h

end FirstQuadrantRestrictionClassTests
