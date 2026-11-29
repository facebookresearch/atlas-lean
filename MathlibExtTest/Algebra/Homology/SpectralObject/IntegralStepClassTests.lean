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

import MathlibExt.Algebra.Homology.SpectralObject.StepClassToPage
import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# A nonzero integral step class in a spectral quotient

The native mapping-cone spectral object of 0 → ℤ[0] supplies a concrete step class. The
general step-to-E map with identity outer cuts recovers its value 1 through EIsoH. Its
cycle lift and quotient class are nonzero; multiplying the source class by 2 gives the
actual quotient value 2. All homology coordinates are constructed from the complex.
-/

noncomputable section

open scoped ZeroObject

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

namespace IntegralStepClassTests

private abbrev C := ModuleCat.{0} ℤ
private abbrev Z : C := ModuleCat.of ℤ ℤ
private abbrev c := ComplexShape.up ℤ
private abbrev K : CochainComplex C ℤ := (HomologicalComplex.single C c 0).obj Z
private abbrev O : CochainComplex C ℤ := HomologicalComplex.zero
private abbrev u : O ⟶ K := 0
private abbrev F : Fin 2 ⥤ CochainComplex C ℤ := mk₁ u
private abbrev T := (HomotopyCategory.spectralObjectMappingCone C).precomp F
private abbrev H := HomotopyCategory.homologyFunctor C c 0
private abbrev Y : CategoryTheory.Abelian.SpectralObject C (Fin 2) :=
  T.mapHomologicalFunctor H
private abbrev P := CochainComplex.mappingCone u

private theorem cone_d (i j : ℤ) : P.d i j = 0 := by
  change HomologicalComplex.homotopyCofiber.d u i j = 0
  apply HomologicalComplex.homotopyCofiber.ext_from_X u (i + 1) i rfl
  · exact (CategoryTheory.Limits.isZero_zero C).eq_of_src _ _
  · have h := HomologicalComplex.homotopyCofiber.inrX_d u i j
    have hd : K.d i j = 0 := rfl
    have hz : HomologicalComplex.homotopyCofiber.inrX u i ≫
        (0 : P.X i ⟶ P.X j) = 0 := CategoryTheory.Limits.comp_zero
    have hzero : K.d i j ≫ HomologicalComplex.homotopyCofiber.inrX u j = 0 := by
      rw [hd]
      exact CategoryTheory.Limits.zero_comp
    exact (h.trans hzero).trans hz.symm

private def biprodZeroIso : O.X 1 ⊞ K.X 0 ≅ K.X 0 where
  hom := biprod.snd
  inv := biprod.inr
  hom_inv_id := by
    apply biprod.hom_ext
    · exact (CategoryTheory.Limits.isZero_zero C).eq_of_tgt _ _
    · simp
  inv_hom_id := by simp

private def coneObjectIso : P.X 0 ≅ Z :=
  HomologicalComplex.homotopyCofiber.XIsoBiprod u 0 1 rfl ≪≫
    biprodZeroIso ≪≫ HomologicalComplex.singleObjXSelf c 0 Z

private def coneHomologyIso : P.homology 0 ≅ P.X 0 :=
  (ShortComplex.HomologyData.ofZeros (P.sc 0)
    (by change P.d (c.prev 0) 0 = 0; exact cone_d _ _)
    (by change P.d 0 (c.next 0) = 0; exact cone_d _ _)).left.homologyIso

private abbrev abutmentIso :
    (Y.H 0).obj (mk₁ (homOfLE (bot_le : (⊥ : Fin 2) ≤ (⊤ : Fin 2)))) ≅ Z :=
  show (H.shift (0 : ℤ)).obj ((HomotopyCategory.quotient C c).obj P) ≅ Z from
  (H.isoShiftZero ℤ).app ((HomotopyCategory.quotient C c).obj P) ≪≫
    (HomotopyCategory.homologyFunctorFactors C c 0).app P ≪≫
      coneHomologyIso ≪≫ coneObjectIso

private theorem full : (⊥ : Fin 2) ≤ (⊤ : Fin 2) := bot_le
private abbrev E := Y.E (homOfLE (le_refl (⊥ : Fin 2))) (homOfLE full)
  (homOfLE (le_refl (⊤ : Fin 2))) (-1) 0 1 (by omega) (by omega)
private abbrev quotientMap : Y.stableIntervalStep 0 (⊤ : Fin 2) ⟶ E :=
  Y.stepClassToE 0 (le_refl (⊥ : Fin 2)) full (le_refl (⊤ : Fin 2))
private abbrev chart : E ≅ Z :=
  Y.EIsoH (homOfLE full) (-1) 0 1 (by omega) (by omega) ≪≫ abutmentIso

private theorem recovered : quotientMap ≫ chart.hom = abutmentIso.hom := by
  have h : twoδ₁Toδ₀ (homOfLE (bot_le : (⊥ : Fin 2) ≤ (⊥ : Fin 2)))
      (homOfLE full) (homOfLE (bot_le : (⊥ : Fin 2) ≤ (⊤ : Fin 2)))
      (by subsingleton) = 𝟙 (mk₁ (homOfLE full)) := Subsingleton.elim _ _
  change quotientMap ≫ (Y.EIsoH (homOfLE full) (-1) 0 1 (by omega) (by omega)).hom ≫
      abutmentIso.hom = abutmentIso.hom
  have he := Y.stepClassToE_identity_hom 0 full
  have hr : quotientMap ≫
      (Y.EIsoH (homOfLE full) (-1) 0 1 (by omega) (by omega)).hom = 𝟙 _ := by
    change Y.stepClassToE 0 (le_refl (⊥ : Fin 2)) full (le_refl (⊤ : Fin 2)) ≫
      (Y.EIsoH (homOfLE full) (-1) 0 1 (by omega) (by omega)).hom = 𝟙 _
    have hid : (Y.H 0).map (𝟙 (mk₁ (homOfLE full))) =
        𝟙 ((Y.H 0).obj (mk₁ (homOfLE full))) := (Y.H 0).map_id _
    exact he.trans ((congrArg (Y.H 0).map h).trans hid)
  have hc := congrArg
    (fun f : Y.stableIntervalStep 0 (⊤ : Fin 2) ⟶
      (Y.H 0).obj (mk₁ (homOfLE full)) => f ≫ abutmentIso.hom) hr
  exact (Category.assoc quotientMap
    (Y.EIsoH (homOfLE full) (-1) 0 1 (by omega) (by omega)).hom abutmentIso.hom).symm.trans
      (hc.trans (Category.id_comp abutmentIso.hom))

private def unitStep : ↥(Y.stableIntervalStep 0 (⊤ : Fin 2)) := abutmentIso.inv.hom 1

private theorem class_one : chart.hom.hom (quotientMap.hom unitStep) = 1 := by
  have h := congrArg (fun f : Y.stableIntervalStep 0 (⊤ : Fin 2) ⟶ Z => f.hom unitStep)
    recovered
  change chart.hom.hom (quotientMap.hom unitStep) = abutmentIso.hom.hom unitStep at h
  rw [h]
  have hunit := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) abutmentIso.inv_hom_id
  simpa only [unitStep, ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using hunit

example : chart.hom.hom (quotientMap.hom unitStep) = 1 := class_one

example : quotientMap.hom unitStep ≠ 0 := by
  intro h
  have hn := class_one
  rw [h, map_zero] at hn
  exact (by decide : (0 : ℤ) ≠ 1) hn

example : chart.hom.hom (quotientMap.hom (unitStep + unitStep)) = 2 := by
  rw [map_add, map_add, class_one]
  rfl

example :
    (Y.stepClassToCycles 0 (le_refl (⊥ : Fin 2)) full).hom unitStep ≠ 0 := by
  intro h
  have hn := class_one
  change chart.hom.hom
      ((Y.πE (homOfLE (le_refl (⊥ : Fin 2))) (homOfLE full)
        (homOfLE (le_refl (⊤ : Fin 2))) (-1) 0 1 (by omega) (by omega)).hom
          ((Y.stepClassToCycles 0 (le_refl (⊥ : Fin 2)) full).hom unitStep)) = 1 at hn
  rw [h, map_zero, map_zero] at hn
  exact (by decide : (0 : ℤ) ≠ 1) hn

example : Y.stepClassToE 0 (bot_le : (⊥ : Fin 2) ≤ (⊥ : Fin 2)) full
    (le_top : (⊤ : Fin 2) ≤ (⊤ : Fin 2)) = Y.stableIntervalStepToStable 0 full :=
  Y.stepClassToE_stable 0 full

end IntegralStepClassTests
