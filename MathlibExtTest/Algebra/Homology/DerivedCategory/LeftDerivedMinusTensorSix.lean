/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.ProjectiveResolutionMinusSingleClasses
public import MathlibExt.CategoryTheory.Abelian.Projective.PresentationComplex
public import MathlibExt.Algebra.Category.ModuleCat.TensorBifunctor
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.ZMod.Basic

/-!
# Integral tensor singleton classes

The presentation `ℤ —×6→ ℤ → ZMod 6` supplies the projective resolution.
Tensoring by `ZMod 6` gives nonzero degree-zero and degree-one classes.
The tensor unit is inserted through cycles and the original homology
projection before localization, derived computation, or any reader.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped TensorProduct

namespace MathlibExtTest.DerivedCategory.LeftSingletonTensorSix

abbrev C := ModuleCat.{0} ℤ
abbrev M : C := ModuleCat.of ℤ ℤ
abbrev V : C := ModuleCat.of ℤ (ZMod 6)
abbrev BF : C ⥤ C ⥤ C := ModuleCat.tensorBifunctorAt ℤ
abbrev F : C ⥤ C := BF.obj V

local instance instDerivedCategory : HasDerivedCategory.{1} C := HasDerivedCategory.standard C

local instance instTensorPreservesFiniteColimits : PreservesFiniteColimits F := by
  let e := (ModuleCat.tensorBifunctorAtNativeIso ℤ).app V
  letI : PreservesColimits ((MonoidalCategory.curriedTensor C).obj V) := by infer_instance
  letI : PreservesColimits F := preservesColimits_of_natIso e.symm
  infer_instance

def sixMap : M ⟶ M := ModuleCat.ofHom ((6 : ℤ) • (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
def quotientMap : M ⟶ V := ModuleCat.ofHom ((Int.castAddHom (ZMod 6)).toIntLinearMap)

def presentation : ShortComplex C := ShortComplex.mk sixMap quotientMap (by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change (((6 : ℤ) • x : ℤ) : ZMod 6) = 0
  rw [smul_eq_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact ⟨x, rfl⟩)

theorem presentation_shortExact : presentation.ShortExact := by
  refine ModuleCat.shortComplex_shortExact presentation ?_ ?_ ZMod.intCast_surjective
  · intro x
    change (x : ZMod 6) = 0 ↔ ∃ y : ℤ, (6 : ℤ) • y = x
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    constructor <;> rintro ⟨y, hy⟩ <;>
      exact ⟨y, by simpa only [smul_eq_mul] using hy.symm⟩
  · intro x y h
    change (6 : ℤ) • x = (6 : ℤ) • y at h
    exact mul_left_cancel₀ (by decide : (6 : ℤ) ≠ 0) (by simpa only [smul_eq_mul] using h)

def P : ProjectiveResolution V := ProjectiveResolution.ofPresentation presentation presentation_shortExact
abbrev K := (F.mapHomologicalComplex (.down ℕ)).obj P.complex

theorem resolution_d : P.complex.d 1 0 = sixMap :=
  ProjectiveResolution.presentationComplex_d_zero presentation

theorem resolution_augmentation : P.π.f 0 = quotientMap :=
  ProjectiveResolution.presentationAugmentation_f_zero presentation

theorem tensor_d_one : K.d 1 0 = 0 := by
  change F.map (P.complex.d 1 0) = 0
  rw [resolution_d]
  change F.map ((6 : ℤ) • 𝟙 M) = 0
  rw [Functor.map_zsmul, Functor.map_id]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro t
  change (6 : ℤ) • t = 0
  apply (TensorProduct.rid ℤ (ZMod 6)).injective
  simp only [map_zsmul, map_zero, zsmul_eq_mul]
  rw [show (6 : ZMod 6) = 0 by decide, zero_mul]

theorem tensor_d_two : K.d 2 1 = 0 := by
  change F.map (P.complex.d 2 1) = 0
  rw [ProjectiveResolution.presentationComplex_d_succ presentation 0, Functor.map_zero]

def rawZeroMap : M ⟶ K.X 0 := ModuleCat.ofHom (TensorProduct.mk ℤ (ZMod 6) ℤ 1)
def rawOneMap : M ⟶ K.X 1 := ModuleCat.ofHom (TensorProduct.mk ℤ (ZMod 6) ℤ 1)

def zeroClassMap : M ⟶ K.homology 0 :=
  K.liftCycles rawZeroMap 0 rfl (by
    rw [K.shape 0 0 (by simp [ComplexShape.down_Rel]), comp_zero]) ≫ K.homologyπ 0

def oneClassMap : M ⟶ K.homology 1 :=
  K.liftCycles rawOneMap 0 rfl (by rw [tensor_d_one, comp_zero]) ≫ K.homologyπ 1

def zeroClass : K.homology 0 := zeroClassMap (1 : ℤ)
def oneClass : K.homology 1 := oneClassMap (1 : ℤ)

def zeroTermReader : K.X 0 ⟶ V := ModuleCat.ofHom ((TensorProduct.rid ℤ (ZMod 6)).toLinearMap)
def oneTermReader : K.X 1 ⟶ V := ModuleCat.ofHom ((TensorProduct.rid ℤ (ZMod 6)).toLinearMap)

def zeroClassReader : K.homology 0 ⟶ V :=
  K.homologyι 0 ≫ K.descOpcycles zeroTermReader 1 rfl (by rw [tensor_d_one, zero_comp])

def oneClassReader : K.homology 1 ⟶ V :=
  K.homologyι 1 ≫ K.descOpcycles oneTermReader 2 rfl (by rw [tensor_d_two, zero_comp])

theorem zeroClassMap_reader : zeroClassMap ≫ zeroClassReader = rawZeroMap ≫ zeroTermReader := by
  simp only [zeroClassMap, zeroClassReader, Category.assoc,
    HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.liftCycles_i_assoc,
    HomologicalComplex.p_descOpcycles]

theorem oneClassMap_reader : oneClassMap ≫ oneClassReader = rawOneMap ≫ oneTermReader := by
  simp only [oneClassMap, oneClassReader, Category.assoc,
    HomologicalComplex.homology_π_ι_assoc, HomologicalComplex.liftCycles_i_assoc,
    HomologicalComplex.p_descOpcycles]

theorem zeroClass_read : zeroClassReader zeroClass = 1 := by
  change (zeroClassMap ≫ zeroClassReader) (1 : ℤ) = 1
  rw [zeroClassMap_reader]
  change (TensorProduct.rid ℤ (ZMod 6)) ((1 : ZMod 6) ⊗ₜ[ℤ] (1 : ℤ)) = 1
  simp only [TensorProduct.rid_tmul, one_smul]

theorem oneClass_read : oneClassReader oneClass = 1 := by
  change (oneClassMap ≫ oneClassReader) (1 : ℤ) = 1
  rw [oneClassMap_reader]
  change (TensorProduct.rid ℤ (ZMod 6)) ((1 : ZMod 6) ⊗ₜ[ℤ] (1 : ℤ)) = 1
  simp only [TensorProduct.rid_tmul, one_smul]

def resolutionClassMap (p : ℕ) : K.homology p ⟶
    (F.leftDerivedFunctorMinusSingleHomology p).obj V :=
  (P.coefficientExtendHomologyIso F p).inv ≫
    P.minusResolutionCohomologyClassMap F (-(p : ℤ))

def singletonZeroClass := resolutionClassMap 0 zeroClass
def singletonOneClass := resolutionClassMap 1 oneClass

def singletonReader (p : ℕ) : (F.leftDerivedFunctorMinusSingleHomology p).obj V ⟶ K.homology p :=
  ((F.leftDerivedFunctorMinusSingleIso p).app V).hom ≫ (P.isoLeftDerivedObj F p).hom

theorem resolutionClassMap_reader (p : ℕ) : resolutionClassMap p ≫ singletonReader p = 𝟙 _ := by
  rw [resolutionClassMap, singletonReader, F.leftDerivedFunctorMinusSingleIso_app_eq P p]
  simp only [Category.assoc, ProjectiveResolution.minusResolutionCohomologyClassMap_reader_assoc,
    Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id, Category.id_comp]

def zeroDetector := singletonReader 0 ≫ zeroClassReader
def oneDetector := singletonReader 1 ≫ oneClassReader
def productReader : F.obj V ⟶ V := ModuleCat.ofHom (LinearMap.mul' ℤ (ZMod 6))
def counitDetector := F.leftDerivedFunctorMinusSingleCounit.app V ≫ productReader

def sourceTwo : V ⟶ V := (2 : ℤ) • 𝟙 V
def coefficientTwo : F ⟶ F := BF.map sourceTwo

theorem coefficientTwo_eq : coefficientTwo = (2 : ℤ) • 𝟙 F := by
  simp only [coefficientTwo, sourceTwo, Functor.map_zsmul, Functor.map_id]

def resolutionTwo : ProjectiveResolution.Hom P P sourceTwo :=
  { hom := (2 : ℤ) • 𝟙 P.complex
    hom_f_zero_comp_π_f_zero := by
      rw [ChainComplex.single₀_map_f_zero]
      change ((2 : ℤ) • 𝟙 (P.complex.X 0)) ≫ P.π.f 0 = P.π.f 0 ≫ ((2 : ℤ) • 𝟙 V)
      simp only [zsmul_comp, comp_zsmul, Category.id_comp, Category.comp_id] }

theorem coefficientTwo_complex :
    (coefficientTwo.mapHomologicalComplex (.down ℕ)).app P.complex = (2 : ℤ) • 𝟙 K := by
  ext n
  change coefficientTwo.app (P.complex.X n) = (2 : ℤ) • 𝟙 (K.X n)
  rw [coefficientTwo_eq, NatTrans.app_zsmul, NatTrans.id_app]

theorem resolutionTwo_complex :
    (F.mapHomologicalComplex (.down ℕ)).map resolutionTwo.hom = (2 : ℤ) • 𝟙 K := by
  change (F.mapHomologicalComplex (.down ℕ)).map ((2 : ℤ) • 𝟙 P.complex) = _
  rw [Functor.map_zsmul, Functor.map_id]

theorem homology_two (p : ℕ) : homologyMap ((2 : ℤ) • 𝟙 K) p = (2 : ℤ) • 𝟙 (K.homology p) := by
  change (HomologicalComplex.homologyFunctor C (.down ℕ) p).map ((2 : ℤ) • 𝟙 K) = _
  rw [Functor.map_zsmul, Functor.map_id]

end MathlibExtTest.DerivedCategory.LeftSingletonTensorSix
