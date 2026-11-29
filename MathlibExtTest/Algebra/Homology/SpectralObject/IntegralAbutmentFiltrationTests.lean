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

import MathlibExt.Algebra.Homology.SpectralObject.AbutmentFiltration
import Mathlib.Algebra.Homology.HomotopyCategory.SpectralObject
import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
import Mathlib.Algebra.Homology.Single
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-!
# Integral endpoint-filtration coordinates

The two-stage filtration is the actual cochain map 0 → ℤ[0]. Its mapping-cone spectral
object has a nonzero degree-zero abutment. The restriction-kernel API recovers its zero
and full endpoint subobjects, and the spectral endomorphism twice the identity sends the
unit of the full filtered subobject to 2. No spectral-object exactness, comparison
isomorphism or nonvanishing result is supplied as a hypothesis.
-/

noncomputable section

open scoped ZeroObject

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject

namespace IntegralAbutmentFiltrationTests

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

private abbrev abutmentIso : Y.stableIntervalAbutment 0 ≅ Z :=
  show (H.shift (0 : ℤ)).obj ((HomotopyCategory.quotient C c).obj P) ≅ Z from
  (H.isoShiftZero ℤ).app ((HomotopyCategory.quotient C c).obj P) ≪≫
    (HomotopyCategory.homologyFunctorFactors C c 0).app P ≪≫
      coneHomologyIso ≪≫ coneObjectIso

private abbrev twice : Y ⟶ Y where
  hom n := 𝟙 (Y.H n) + 𝟙 (Y.H n)
  comm n₀ n₁ h _ _ _ f g := by
    change Y.δ f g n₀ n₁ h ≫ (𝟙 _ + 𝟙 _) = (𝟙 _ + 𝟙 _) ≫ Y.δ f g n₀ n₁ h
    simp only [CategoryTheory.Preadditive.comp_add, CategoryTheory.Preadditive.add_comp,
      Category.comp_id, Category.id_comp]

private theorem twice_app (n : ℤ) (D : ComposableArrows (Fin 2) 1) :
    (twice.hom n).app D = 𝟙 _ + 𝟙 _ := rfl

private theorem upper_zero :
    IsZero ((Y.H 0).obj (mk₁ (stableIntervalRight (⊤ : Fin 2)))) := by
  have h : stableIntervalRight (⊤ : Fin 2) = 𝟙 (⊤ : Fin 2) := Subsingleton.elim _ _
  rw [h]
  exact Y.isZero_H_map_mk₁_of_isIso 0 (𝟙 (⊤ : Fin 2))

private theorem lower_zero : IsZero (Y.stableIntervalStep 0 (⊥ : Fin 2)) := by
  change IsZero ((Y.H 0).obj (mk₁ (stableIntervalLeftMiddle (⊥ : Fin 2))))
  have h : stableIntervalLeftMiddle (⊥ : Fin 2) = 𝟙 (⊥ : Fin 2) := Subsingleton.elim _ _
  rw [h]
  exact Y.isZero_H_map_mk₁_of_isIso 0 (𝟙 (⊥ : Fin 2))

private theorem restriction_zero : Y.stableIntervalAbutmentRestriction 0 (⊤ : Fin 2) = 0 :=
  upper_zero.eq_of_tgt _ _

private def filteredUnit : Z ⟶ (Y.stableIntervalKernelFiltration 0 (⊤ : Fin 2) : C) :=
  factorThruKernelSubobject (Y.stableIntervalAbutmentRestriction 0 (⊤ : Fin 2))
    abutmentIso.inv (by rw [restriction_zero, comp_zero])

private theorem filteredUnit_arrow :
    filteredUnit ≫ (Y.stableIntervalKernelFiltration 0 (⊤ : Fin 2)).arrow =
      abutmentIso.inv :=
  factorThruKernelSubobject_comp_arrow _ _ _

private theorem filteredUnit_arrow_assoc {M : C}
    (f : Y.stableIntervalAbutment 0 ⟶ M) :
    filteredUnit ≫ (Y.stableIntervalKernelFiltration 0 (⊤ : Fin 2)).arrow ≫ f =
      abutmentIso.inv ≫ f := by
  rw [← Category.assoc, filteredUnit_arrow]

example : Y.stableIntervalKernelFiltration 0 (⊥ : Fin 2) = ⊥ :=
  Y.stableIntervalKernelFiltration_eq_bot 0 (⊥ : Fin 2) lower_zero

example : Y.stableIntervalKernelFiltration 0 (⊤ : Fin 2) = ⊤ :=
  Y.stableIntervalKernelFiltration_eq_top 0 (⊤ : Fin 2) upper_zero

example : abutmentIso.hom.hom (abutmentIso.inv.hom (1 : ℤ)) = 1 := by
  have h := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) abutmentIso.inv_hom_id
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] using h

example : abutmentIso.inv.hom (1 : ℤ) ≠ 0 := by
  intro h
  have hh := congrArg (fun f : Z ⟶ Z => f.hom (1 : ℤ)) abutmentIso.inv_hom_id
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.hom_id, LinearMap.id_apply] at hh
  rw [h, map_zero] at hh
  exact (by decide : (0 : ℤ) ≠ 1) hh

example :
    (filteredUnit ≫ twice.stableIntervalKernelMap 0 (⊤ : Fin 2) ≫
      (Y.stableIntervalKernelFiltration 0 (⊤ : Fin 2)).arrow ≫ abutmentIso.hom).hom
        (1 : ℤ) = 2 := by
  have he : filteredUnit ≫ twice.stableIntervalKernelMap 0 (⊤ : Fin 2) ≫
      (Y.stableIntervalKernelFiltration 0 (⊤ : Fin 2)).arrow ≫ abutmentIso.hom =
        𝟙 Z + 𝟙 Z := by
    rw [twice.stableIntervalKernelMap_arrow_assoc, filteredUnit_arrow_assoc,
      twice_app]
    change abutmentIso.inv ≫ (𝟙 (Y.stableIntervalAbutment 0) +
        𝟙 (Y.stableIntervalAbutment 0)) ≫ abutmentIso.hom = 𝟙 Z + 𝟙 Z
    simp only [CategoryTheory.Preadditive.comp_add, CategoryTheory.Preadditive.add_comp,
      Category.comp_id, Category.id_comp, Iso.inv_hom_id]
  rw [he]
  rfl

example :
    (filteredUnit ≫ twice.stableIntervalKernelMap 0 (⊤ : Fin 2) ≫
      (Y.stableIntervalKernelFiltration 0 (⊤ : Fin 2)).arrow ≫ abutmentIso.hom).hom
        (1 : ℤ) ≠ 0 := by
  have he : filteredUnit ≫ twice.stableIntervalKernelMap 0 (⊤ : Fin 2) ≫
      (Y.stableIntervalKernelFiltration 0 (⊤ : Fin 2)).arrow ≫ abutmentIso.hom =
        𝟙 Z + 𝟙 Z := by
    rw [twice.stableIntervalKernelMap_arrow_assoc, filteredUnit_arrow_assoc,
      twice_app]
    change abutmentIso.inv ≫ (𝟙 (Y.stableIntervalAbutment 0) +
        𝟙 (Y.stableIntervalAbutment 0)) ≫ abutmentIso.hom = 𝟙 Z + 𝟙 Z
    simp only [CategoryTheory.Preadditive.comp_add, CategoryTheory.Preadditive.add_comp,
      Category.comp_id, Category.id_comp, Iso.inv_hom_id]
  rw [he]
  exact (by decide : (2 : ℤ) ≠ 0)

example :
    (Y.stableIntervalImageKernelIso 0 (⊤ : Fin 2)).hom ≫
        twice.stableIntervalKernelMap 0 (⊤ : Fin 2) =
      twice.stableIntervalImageMap 0 (⊤ : Fin 2) ≫
        (Y.stableIntervalImageKernelIso 0 (⊤ : Fin 2)).hom :=
  (twice.stableIntervalImageKernelIso_naturality 0 (⊤ : Fin 2)).symm

end IntegralAbutmentFiltrationTests
