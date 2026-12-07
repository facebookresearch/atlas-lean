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

import MathlibExt.Algebra.Homology.SpectralSequencePairingNaturality
import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Nonzero integral representatives and window descent

The complete two-step filtration is zero below cut0 and ℤ[0] from cut0 onwards. The native
mapping-cone construction supplies its spectral object. The unit in the interval(−1,0)
lifts to window cycles and projects to a nonzero quotient class. A detector descends
through the actual boundary cokernel, and the integral tensor of two quotient units has
value1 under the unit product. This tests the representative/window infrastructure; no
IntervalPairing or its naturality/Leibniz outcomes are assumed.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.MonoidalCategory
open CategoryTheory.Abelian.SpectralObject
open scoped Classical ZeroObject TensorProduct

namespace IntegralWindowDescentTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev c := ComplexShape.up ℤ
private abbrev K : CochainComplex C ℤ := (HomologicalComplex.single C c 0).obj Z
private abbrev O : CochainComplex C ℤ := HomologicalComplex.zero
private abbrev u : O ⟶ K := 0

private def cut (i : EInt) : Fin 2 := if i < (0 : EInt) then 0 else 1

private theorem cut_monotone : Monotone cut := by
  intro i j hij
  by_cases hi : i < (0 : EInt)
  · by_cases hj : j < (0 : EInt)
    · simpa only [cut, if_pos hi, if_pos hj] using (le_rfl : (0 : Fin 2) ≤ 0)
    · simpa only [cut, if_pos hi, if_neg hj] using (by decide : (0 : Fin 2) ≤ 1)
  · have hj : ¬ j < (0 : EInt) := fun hj => hi (lt_of_le_of_lt hij hj)
    simpa only [cut, if_neg hi, if_neg hj] using (le_rfl : (1 : Fin 2) ≤ 1)

private def cutFunctor : EInt ⥤ Fin 2 where
  obj := cut
  map f := homOfLE (cut_monotone (leOfHom f))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private abbrev F := cutFunctor ⋙ mk₁ u
private abbrev T := (HomotopyCategory.spectralObjectMappingCone C).precomp F
private abbrev H := HomotopyCategory.homologyFunctor C c 0
private abbrev Y : CategoryTheory.Abelian.SpectralObject C EInt := T.mapHomologicalFunctor H
private abbrev P := CochainComplex.mappingCone u

private theorem cone_d (i j : ℤ) : P.d i j = 0 := by
  change HomologicalComplex.homotopyCofiber.d u i j = 0
  apply HomologicalComplex.homotopyCofiber.ext_from_X u (i + 1) i rfl
  · exact (CategoryTheory.Limits.isZero_zero C).eq_of_src _ _
  · have hd := HomologicalComplex.homotopyCofiber.inrX_d u i j
    have hz : K.d i j ≫ HomologicalComplex.homotopyCofiber.inrX u j = 0 := by
      change (0 : K.X i ⟶ K.X j) ≫ _ = 0
      exact CategoryTheory.Limits.zero_comp
    have hr : HomologicalComplex.homotopyCofiber.inrX u i ≫
        (0 : P.X i ⟶ P.X j) = 0 := CategoryTheory.Limits.comp_zero
    exact (hd.trans hz).trans hr.symm

private def zeroBiprodIso : O.X 1 ⊞ K.X 0 ≅ K.X 0 where
  hom := biprod.snd
  inv := biprod.inr
  hom_inv_id := by
    apply biprod.hom_ext
    · exact (CategoryTheory.Limits.isZero_zero C).eq_of_tgt _ _
    · simp
  inv_hom_id := by simp

private abbrev coneObjectIso : P.X 0 ≅ Z :=
  HomologicalComplex.homotopyCofiber.XIsoBiprod u 0 1 rfl ≪≫ zeroBiprodIso ≪≫
    HomologicalComplex.singleObjXSelf c 0 Z

private abbrev coneHomologyIso : P.homology 0 ≅ P.X 0 :=
  (ShortComplex.HomologyData.ofZeros (P.sc 0)
    (by change P.d (c.prev 0) 0 = 0; exact cone_d _ _)
    (by change P.d 0 (c.next 0) = 0; exact cone_d _ _)).left.homologyIso

private theorem intervalCone :
    T.ω₁.obj (mk₁ (homOfLE (show ((-1 : ℤ) : EInt) ≤ (0 : EInt) by decide))) =
      (HomotopyCategory.quotient C c).obj P := by
  have hmap : F.map (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide)) = u := by
    change (mk₁ u).map (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) = u
    rfl
  change (HomotopyCategory.quotient C c).obj
      (CochainComplex.mappingCone (F.map (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide)))) = _
  rw [hmap]
  rfl

private abbrev intervalIso : Y.intervalH 0 (-1) 0 (by omega) ≅ Z :=
  (H.shift (0 : ℤ)).mapIso (eqToIso intervalCone) ≪≫
    (H.isoShiftZero ℤ).app ((HomotopyCategory.quotient C c).obj P) ≪≫
      (HomotopyCategory.homologyFunctorFactors C c 0).app P ≪≫
        coneHomologyIso ≪≫ coneObjectIso

private abbrev cycles : C := Y.windowCycles 0 0 1 (by omega)
private abbrev W : C := Y.windowE 0 0 1 1 (by omega) (by omega)
private abbrev lift := Y.windowToCycles 0 0 1 (by omega)
private abbrev π := Y.windowπ 0 0 1 1 (by omega) (by omega)
private abbrev boundary := Y.windowBoundary 0 0 1 1 (by omega) (by omega)

private abbrev chart : W ≅ Z := by
  change Y.E (𝟙 ((-1 : ℤ) : EInt))
      (homOfLE (show ((-1 : ℤ) : EInt) ≤ (0 : EInt) by decide)) (𝟙 (0 : EInt))
      (-1) 0 1 (by omega) (by omega) ≅ Z
  exact Y.EIsoH (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide))
    (-1) 0 1 (by omega) (by omega) ≪≫ intervalIso

private theorem representative_chart : lift ≫ π ≫ chart.hom = intervalIso.hom := by
  have hπ := Y.πE_EIsoH_hom
    (homOfLE (show ((-1 : ℤ) : EInt) ≤ (0 : EInt) by decide)) (-1) 0 1 (by omega) (by omega)
  have hc := Y.cyclesIsoH_inv_hom_id
    (homOfLE (show ((-1 : ℤ) : EInt) ≤ (0 : EInt) by decide)) 0 1 (by omega)
  change π ≫ (Y.EIsoH (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide))
    (-1) 0 1 (by omega) (by omega)).hom =
      (Y.cyclesIsoH (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide)) 0 1 (by omega)).hom at hπ
  change lift ≫
      (Y.cyclesIsoH (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide)) 0 1 (by omega)).hom = 𝟙 _ at hc
  have h : lift ≫ π ≫ (Y.EIsoH (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide))
      (-1) 0 1 (by omega) (by omega)).hom = 𝟙 _ := by
    rw [hπ]
    exact hc
  have hdet := congrArg (fun f : Y.intervalH 0 (-1) 0 (by omega) ⟶
    Y.intervalH 0 (-1) 0 (by omega) => f ≫ intervalIso.hom) h
  change lift ≫ π ≫ ((Y.EIsoH
    (homOfLE (show ((-1 : ℤ) : EInt) ≤ 0 by decide))
    (-1) 0 1 (by omega) (by omega)).hom ≫ intervalIso.hom) = intervalIso.hom
  simpa only [Iso.trans_hom, Category.assoc, Category.id_comp] using hdet

private abbrev detector : cycles ⟶ Z := π ≫ chart.hom

private theorem detector_boundary : boundary ≫ detector = 0 := by
  have hb := Y.windowBoundary_π 0 0 1 1 (by omega) (by omega)
  exact (Category.assoc boundary π chart.hom).symm.trans
    ((congrArg (fun f => f ≫ chart.hom) hb).trans CategoryTheory.Limits.zero_comp)

private abbrev cofork : CokernelCofork boundary := Y.windowCofork 0 0 1 1 (by omega) (by omega)
private abbrev hc : IsColimit cofork := Y.windowCoforkIsColimit 0 0 1 1 (by omega) (by omega)
private abbrev descended : W ⟶ Z := hc.desc (CokernelCofork.ofπ detector detector_boundary)

private theorem descended_chart : descended = chart.hom := by
  apply (cancel_epi π).1
  exact hc.fac (CokernelCofork.ofπ detector detector_boundary) WalkingParallelPair.one

private abbrev unitInterval : ↥(Y.intervalH 0 (-1) 0 (by omega)) := intervalIso.inv.hom 1
private abbrev unitWindow : ↥W := (lift ≫ π).hom unitInterval

private theorem unit_chart : chart.hom.hom unitWindow = 1 := by
  have h := congrArg (fun f : Y.intervalH 0 (-1) 0 (by omega) ⟶ Z => f.hom unitInterval)
    representative_chart
  change chart.hom.hom unitWindow = intervalIso.hom.hom unitInterval at h
  have hi := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) intervalIso.inv_hom_id
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] at hi
  exact h.trans hi

example : IsColimit cofork := hc

example : boundary ≫ detector = 0 := detector_boundary

example : chart.hom.hom unitWindow = 1 := unit_chart

example : unitWindow ≠ 0 := by
  intro h
  have hx := unit_chart
  rw [h, map_zero] at hx
  exact (by decide : (0 : ℤ) ≠ 1) hx

example : descended.hom unitWindow = 1 := by
  rw [descended_chart]
  exact unit_chart

private abbrev productDetector : W ⊗ W ⟶ Z :=
  (chart.hom ⊗ₘ chart.hom) ≫ (λ_ Z).hom

example : productDetector.hom (unitWindow ⊗ₜ[ℤ] unitWindow) = (1 : ℤ) := by
  change (λ_ Z).hom ((chart.hom ⊗ₘ chart.hom) (unitWindow ⊗ₜ[ℤ] unitWindow)) = 1
  rw [ModuleCat.MonoidalCategory.tensorHom_tmul, unit_chart,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
  exact one_smul ℤ (1 : ℤ)

example : productDetector.hom (unitWindow ⊗ₜ[ℤ] unitWindow) ≠ (0 : ℤ) := by
  have h : productDetector.hom (unitWindow ⊗ₜ[ℤ] unitWindow) = (1 : ℤ) := by
    change (λ_ Z).hom ((chart.hom ⊗ₘ chart.hom) (unitWindow ⊗ₜ[ℤ] unitWindow)) = 1
    rw [ModuleCat.MonoidalCategory.tensorHom_tmul, unit_chart,
      ModuleCat.MonoidalCategory.leftUnitor_hom_apply]
    exact one_smul ℤ (1 : ℤ)
  rw [h]
  decide

end IntegralWindowDescentTests
