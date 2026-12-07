/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.TrivialCoefficientHomology
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.AbelianProjectiveFlat
public import MathlibExt.Algebra.Homology.ChevalleyEilenberg.HomologyDegreeOne
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Torsion coefficients in the actual CE Lie-map comparison

The integral one-generator abelian Lie algebra supplies projective CE
terms and flat native homology. Its trivial coefficient module is
`ZMod 6`. The constructed coefficient comparison therefore needs no
flatness of that coefficient module. A nonzero actual coefficient
homology class is detected by the native tensor unit map. Doubling the
Lie generator has a nonzero value, while subsequent tripling kills it.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits ChevalleyEilenberg
open scoped TensorProduct ModuleCat.UniverseTensor

namespace TrivialTorsionCoefficientTests

private abbrev L := ℤ
local instance : LieRing L := LieRing.ofAssociativeRing
local instance : LieAlgebra ℤ L := LieAlgebra.ofAssociativeAlgebra
private abbrev MC := ModuleCat.{0} ℤ
private abbrev M0 := TrivialLieModule ℤ L (ZMod 6)
private abbrev M : MC := ModuleCat.of ℤ M0
private abbrev D := coefficientComplex ℤ L M

private theorem bracket_zero (a b : L) : ⁅a, b⁆ = 0 := by
  simp only [LieRing.of_associative_ring_bracket, mul_comm, sub_self]

local instance : IsLieAbelian L := ⟨bracket_zero⟩
private abbrev source := AbelianProjectiveFlat.eligible ℤ L

private theorem differential_zero (n : ℕ) : coefficientDifferential ℤ L M n = 0 := by
  rw [TrivialCoefficientHomology.differential_eq_tensor,
    AbelianProjectiveFlat.differential_zero]
  apply TensorProduct.ext'
  intro a m
  simp only [LinearMap.rTensor_tmul, LinearMap.zero_apply, TensorProduct.zero_tmul]

private theorem zeroDifferential : HomologicalComplex.ZeroDifferential D := by
  intro i j
  by_cases h : i = j + 1
  · subst i
    rw [coefficientComplex_d_succ, differential_zero]
    rfl
  · exact coefficientComplex_d_eq_zero ℤ L M i j h

private def oneM : M0 := (TrivialLieModule.equiv ℤ L (ZMod 6)).symm 1
private def generator : ⋀[ℤ]^1 L := HomologyOne.generator ℤ L 1
private def class : D.homology 1 := (D.zeroDifferentialHomologyIso 1 zeroDifferential).inv
  (generator ⊗ₜ[ℤ] oneM)

private def coefficientDetector : (⋀[ℤ]^1 L) ⊗[ℤ] M0 →ₗ[ℤ] M0 :=
  (TensorProduct.lid ℤ M0).toLinearMap.comp
    (TensorProduct.map (exteriorPower.oneEquiv ℤ L).toLinearMap (LinearMap.id : M0 →ₗ[ℤ] M0))

private def read : D.homology 1 →ₗ[ℤ] ZMod 6 :=
  (TrivialLieModule.equiv ℤ L (ZMod 6)).toLinearMap.comp
    (coefficientDetector.comp (D.zeroDifferentialHomologyIso 1 zeroDifferential).hom.hom)

private theorem read_class : read class = 1 := by
  rw [read, LinearMap.comp_apply, LinearMap.comp_apply, class,
    ModuleCat.hom_inv_apply]
  simp only [coefficientDetector, LinearMap.comp_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, generator, HomologyOne.generator, LinearEquiv.apply_symm_apply,
    TensorProduct.lid_tmul, one_smul, oneM]

private theorem six_class : (6 : ℤ) • class = 0 := by
  apply (D.zeroDifferentialHomologyIso 1 zeroDifferential).toLinearEquiv.injective
  rw [map_smul, class, ModuleCat.hom_inv_apply, map_zero, TensorProduct.smul_tmul']
  have h : (6 : ℤ) • oneM = 0 := by
    apply (TrivialLieModule.equiv ℤ L (ZMod 6)).injective
    simp only [map_smul, oneM, LinearEquiv.apply_symm_apply, map_zero]
    norm_num
  rw [h, TensorProduct.tmul_zero]

private def scale (a : ℤ) : L →ₗ⁅ℤ⁆ L where
  toLinearMap := a • LinearMap.id
  map_lie' x y := by rw [bracket_zero, bracket_zero, map_zero]

private def modelScale (a : ℤ) : source ⟶ source :=
  ObjectProperty.homMk (canonicalMap ℤ L (scale a))

private abbrev chainScale (a : ℤ) := HomologyProjectiveFlat.trivialCoefficientLieMap ℤ M (modelScale a)

private theorem map_class_scale (a : ℤ) : HomologicalComplex.homologyMap (chainScale a) 1 class =
    a • class := by
  apply (D.zeroDifferentialHomologyIso 1 zeroDifferential).toLinearEquiv.injective
  have h := ConcreteCategory.congr_hom
    (HomologicalComplex.zeroDifferentialHomologyIso_naturality
      (chainScale a) 1 zeroDifferential zeroDifferential) class
  rw [class, ModuleCat.hom_inv_apply] at h
  rw [HomologyProjectiveFlat.trivialCoefficientLieMap_f] at h
  change (D.zeroDifferentialHomologyIso 1 zeroDifferential).hom
      (HomologicalComplex.homologyMap (chainScale a) 1 class) =
    (exteriorPower.map 1 (scale a).toLinearMap generator) ⊗ₜ[ℤ] oneM at h
  have hg : exteriorPower.map 1 (scale a).toLinearMap generator = a • generator := by
    change (nativeComplexMap ℤ L (scale a)).f 1 (HomologyOne.generator ℤ L 1) = _
    rw [HomologyOne.nativeMap_generator]
    change HomologyOne.generator ℤ L (a • (1 : L)) = _
    exact (HomologyOne.generator ℤ L).map_smul a 1
  rw [hg, TensorProduct.smul_tmul] at h
  simpa only [map_smul, class, ModuleCat.hom_inv_apply] using h

example : HomologicalComplex.ZeroDifferential D := zeroDifferential

example : IsIso (HomologyProjectiveFlat.trivialCoefficientHomologyIso ℤ source M 1).hom :=
  inferInstance

example : read class = 1 := read_class

example : class ≠ 0 := by
  intro h
  have hr := congrArg read h
  rw [read_class, map_zero] at hr
  norm_num at hr

example : HomologicalComplex.homologyMap (chainScale 2) 1 class = (2 : ℤ) • class :=
  map_class_scale 2

example : HomologicalComplex.homologyMap (chainScale 2) 1 class ≠ 0 := by
  rw [map_class_scale]
  intro h
  have hr := congrArg read h
  rw [map_smul, read_class, map_zero] at hr
  norm_num at hr

example : HomologicalComplex.homologyMap (chainScale 3) 1
    (HomologicalComplex.homologyMap (chainScale 2) 1 class) = 0 := by
  rw [map_class_scale, map_smul, map_class_scale, smul_smul]
  exact six_class

end TrivialTorsionCoefficientTests
