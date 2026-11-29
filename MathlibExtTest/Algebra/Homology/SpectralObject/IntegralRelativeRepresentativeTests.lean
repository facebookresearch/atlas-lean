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

import MathlibExt.Algebra.Homology.SpectralObjectRelativeRepresentatives
import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# A nonzero integral relative representative

The native cone spectral object of0→ℤ[0] supplies a real interval class. Its four-cut
relative representative has value1 through the native EIsoH chart; doubling gives2, and
four-cut identity naturality preserves it. The source class and quotient are nonzero.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject
open scoped ZeroObject

namespace IntegralRelativeRepresentativeTests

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

private abbrev f : (⊥ : Fin 2) ⟶ (⊤ : Fin 2) := homOfLE bot_le
private abbrev E := Y.E (𝟙 (⊥ : Fin 2)) f (𝟙 (⊤ : Fin 2)) (-1) 0 1 (by omega) (by omega)
private abbrev representative := Y.relativeRepresentative (𝟙 (⊥ : Fin 2)) f
  (𝟙 (⊤ : Fin 2)) 0
private abbrev chart : E ≅ Z := Y.EIsoH f (-1) 0 1 (by omega) (by omega) ≪≫ abutmentIso
private abbrev unitClass := abutmentIso.inv.hom (1 : ℤ)

private theorem recovered : representative ≫ chart.hom = abutmentIso.hom := by
  have hπ := Y.πE_EIsoH_hom f (-1) 0 1 (by omega) (by omega)
  have hc := Y.cyclesIsoH_inv_hom_id f 0 1 (by omega)
  change representative ≫ (Y.EIsoH f (-1) 0 1 (by omega) (by omega)).hom ≫
    abutmentIso.hom = abutmentIso.hom
  have h : representative ≫ (Y.EIsoH f (-1) 0 1 (by omega) (by omega)).hom = 𝟙 _ := by
    change Y.toCycles (𝟙 (⊥ : Fin 2)) f (𝟙 (⊥ : Fin 2) ≫ f) rfl 0 ≫
      Y.πE (𝟙 (⊥ : Fin 2)) f (𝟙 (⊤ : Fin 2)) (-1) 0 1 (by omega) (by omega) ≫
        (Y.EIsoH f (-1) 0 1 (by omega) (by omega)).hom = 𝟙 _
    rw [hπ]
    simpa only [Category.id_comp] using hc
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun g => g ≫ abutmentIso.hom) h).trans (Category.id_comp _))

private theorem value_one : chart.hom.hom (representative.hom unitClass) = 1 := by
  have h := congrArg (fun g : Y.stableIntervalAbutment 0 ⟶ Z => g.hom unitClass) recovered
  change chart.hom.hom (representative.hom unitClass) = abutmentIso.hom.hom unitClass at h
  have hi := congrArg (fun g : Z ⟶ Z => g.hom (1 : ℤ)) abutmentIso.inv_hom_id
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
    LinearMap.id_apply] at hi
  exact h.trans hi

example : chart.hom.hom (representative.hom unitClass) = (1 : ℤ) := value_one

example : chart.hom.hom (representative.hom (unitClass + unitClass)) = (2 : ℤ) := by
  rw [map_add, map_add, value_one]
  rfl

example : representative.hom unitClass ≠ 0 := by
  intro h
  have hx := value_one
  rw [h, map_zero] at hx
  exact (by decide : (0 : ℤ) ≠ 1) hx

example : representative ≫ Y.map (𝟙 (⊥ : Fin 2)) f (𝟙 (⊤ : Fin 2))
    (𝟙 (⊥ : Fin 2)) f (𝟙 (⊤ : Fin 2))
    (𝟙 (mk₃ (𝟙 (⊥ : Fin 2)) f (𝟙 (⊤ : Fin 2))))
      (-1) 0 1 (by omega) (by omega) =
    (Y.H 0).map (homMk₁ (𝟙 (⊥ : Fin 2)) (𝟙 (⊤ : Fin 2)) (by subsingleton)) ≫
      representative :=
  Y.relativeRepresentative_map (𝟙 (⊥ : Fin 2)) f (𝟙 (⊤ : Fin 2))
    (𝟙 (⊥ : Fin 2)) f (𝟙 (⊤ : Fin 2)) (𝟙 _) 0

end IntegralRelativeRepresentativeTests
