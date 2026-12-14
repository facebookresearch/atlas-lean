/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.Hochschild.SymmetricNormalizationAlgebra
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public meta import Mathlib.Tactic.NormNum

/-!
# Nonzero algebra-linear normalization and its kernel

For A = ℚ×ℚ and M = ℚ through the first factor, the class of 1⊗(1,0) has quotient
detector value 1. The normalization section followed by its projection returns that class.
The raw unit 1⊗1 lies in the categorical normalization kernel and has nonzero ambient
detector value. The constructed kernel contraction satisfies its identity on this element.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open ModuleCat.Algebra.Hochschild ModuleCat.Algebra.Hochschild.Symmetric
open scoped TensorProduct

namespace AlgebraNormalizationKernelValueTests

private abbrev A := ℚ × ℚ
local instance : Module A ℚ := Module.compHom ℚ (RingHom.fst ℚ ℚ)
local instance : IsScalarTower ℚ A ℚ where
  smul_assoc r a m := mul_assoc r a.1 m
local instance : SMulCommClass ℚ A ℚ where
  smul_comm r a m := mul_left_comm r a.1 m

private abbrev Q := quotientCarrier ℚ A
private abbrev eL : A := (1, 0)
private def rawWord : ℚ ⊗[ℚ] TensorPower ℚ 1 A :=
  (1 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => eL)
private def normalizedWord : ℚ ⊗[ℚ] TensorPower ℚ 1 Q :=
  (1 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ
    (fun _ : Fin 1 => (unitSubmodule ℚ A).mkQ eL)
private def rawUnit : ℚ ⊗[ℚ] TensorPower ℚ 1 A :=
  (1 : ℚ) ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => (1 : A))
private abbrev raw := algebraRawComplex ℚ A ℚ
private abbrev normalized := algebraNormalizedChainComplex ℚ A ℚ
private abbrev projection := algebraNormalizationProjection ℚ A ℚ
private abbrev inverse := algebraNormalizationInverse ℚ A ℚ
private abbrev K := kernel projection
private abbrev H := algebraNormalizationKernelContraction ℚ A ℚ

private def difference : A →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ - LinearMap.snd ℚ ℚ ℚ
private theorem difference_unit : unitSubmodule ℚ A ≤ LinearMap.ker difference := by
  change Submodule.span ℚ ({1} : Set A) ≤ LinearMap.ker difference
  rw [Submodule.span_le]
  intro x hx
  have h : x = 1 := Set.mem_singleton_iff.mp hx
  subst x
  change difference (1 : A) = 0
  norm_num [difference]

private def quotientDifference : Q →ₗ[ℚ] ℚ :=
  (unitSubmodule ℚ A).liftQ difference difference_unit
private abbrev oneRaw : TensorPower ℚ 1 A ≃ₗ[ℚ] A :=
  PiTensorProduct.subsingletonEquiv (R := ℚ) (s := fun _ : Fin 1 => A) 0
private abbrev oneNormalized : TensorPower ℚ 1 Q ≃ₗ[ℚ] Q :=
  PiTensorProduct.subsingletonEquiv (R := ℚ) (s := fun _ : Fin 1 => Q) 0
private def readRaw : ℚ ⊗[ℚ] TensorPower ℚ 1 A →ₗ[ℚ] ℚ :=
  (LinearMap.fst ℚ ℚ ℚ).comp
    (oneRaw.toLinearMap.comp (TensorProduct.lid ℚ (TensorPower ℚ 1 A)).toLinearMap)
private def readNormalized : ℚ ⊗[ℚ] TensorPower ℚ 1 Q →ₗ[ℚ] ℚ :=
  quotientDifference.comp
    (oneNormalized.toLinearMap.comp (TensorProduct.lid ℚ (TensorPower ℚ 1 Q)).toLinearMap)

private theorem normalized_detector : readNormalized normalizedWord = 1 := by
  change quotientDifference
    (oneNormalized (TensorProduct.lid ℚ (TensorPower ℚ 1 Q) normalizedWord)) = 1
  rw [normalizedWord, TensorProduct.lid_tmul, one_smul,
    PiTensorProduct.subsingletonEquiv_apply_tprod]
  change difference eL = 1
  norm_num [difference, eL]

example : ((projection.f 1).hom rawWord) = normalizedWord := by
  change algebraNormalizationLevelMap ℚ A ℚ 1 rawWord = normalizedWord
  rw [rawWord, algebraNormalizationLevelMap,
    TensorProduct.AlgebraTensorModule.lTensor_tmul, PiTensorProduct.map_tprod]

example : normalizedWord ≠ 0 := by
  intro h
  have hd := congrArg readNormalized h
  rw [normalized_detector, map_zero] at hd
  norm_num at hd

example : (projection.f 1).hom ((inverse.f 1).hom normalizedWord) = normalizedWord := by
  have h := congrArg (fun f : normalized ⟶ normalized => f.f 1)
    (algebraNormalizationInverse_projection ℚ A ℚ)
  exact ConcreteCategory.congr_hom h normalizedWord

private def unitHead : ModuleCat.of A ℚ ⟶ raw.X 1 := ModuleCat.ofHom
  { toFun m := m ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => (1 : A))
    map_add' := by intro m n; exact TensorProduct.add_tmul _ _ _
    map_smul' := by intro a m; rfl }

private theorem quotient_unit : (unitSubmodule ℚ A).mkQ (1 : A) = 0 := by
  change Submodule.Quotient.mk (1 : A) = 0
  rw [Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span (by simp : (1 : A) ∈ ({1} : Set A))

private theorem unitHead_projection : unitHead ≫ projection.f 1 = 0 := by
  apply ModuleCat.hom_ext
  ext m
  change algebraNormalizationLevelMap ℚ A ℚ 1
    (m ⊗ₜ[ℚ] PiTensorProduct.tprod ℚ (fun _ : Fin 1 => (1 : A))) = 0
  rw [algebraNormalizationLevelMap, TensorProduct.AlgebraTensorModule.lTensor_tmul,
    PiTensorProduct.map_tprod, quotient_unit]
  have hz : PiTensorProduct.tprod ℚ (fun _ : Fin 1 => (0 : Q)) = 0 := by
    apply oneNormalized.injective
    rw [PiTensorProduct.subsingletonEquiv_apply_tprod, map_zero]
  rw [hz, TensorProduct.tmul_zero]

private abbrev evalOne := HomologicalComplex.eval (ModuleCat A) (.down ℕ) 1
private abbrev comparison := asIso (kernelComparison projection evalOne)
private def levelKernelUnit : kernel (projection.f 1) :=
  (kernel.lift (projection.f 1) unitHead unitHead_projection).hom (1 : ℚ)
private def kernelUnit : K.X 1 := comparison.inv.hom levelKernelUnit

private theorem comparison_inv_ambient : comparison.inv ≫ (kernel.ι projection).f 1 =
    kernel.ι (projection.f 1) := by
  have h : comparison.hom ≫ kernel.ι (projection.f 1) = (kernel.ι projection).f 1 :=
    kernelComparison_comp_ι projection evalOne
  rw [← h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

private theorem kernelUnit_ambient : ((kernel.ι projection).f 1).hom kernelUnit = rawUnit := by
  have h := ConcreteCategory.congr_hom comparison_inv_ambient levelKernelUnit
  have hl := ConcreteCategory.congr_hom
    (kernel.lift_ι (projection.f 1) unitHead unitHead_projection) (1 : ℚ)
  exact h.trans hl

private theorem rawUnit_detector : readRaw rawUnit = 1 := by
  change (LinearMap.fst ℚ ℚ ℚ)
    (oneRaw (TensorProduct.lid ℚ (TensorPower ℚ 1 A) rawUnit)) = 1
  rw [rawUnit, TensorProduct.lid_tmul, one_smul, PiTensorProduct.subsingletonEquiv_apply_tprod]
  rfl

example : ((kernel.ι projection).f 1).hom kernelUnit = rawUnit := kernelUnit_ambient

example : kernelUnit ≠ 0 := by
  intro h
  have ha := congrArg (fun x => ((kernel.ι projection).f 1).hom x) h
  rw [kernelUnit_ambient, map_zero] at ha
  have hd := congrArg readRaw ha
  rw [rawUnit_detector, map_zero] at hd
  norm_num at hd

example : ((HomologicalComplex.dNext 1 H.hom + HomologicalComplex.prevD 1 H.hom) :
    K.X 1 ⟶ K.X 1).hom kernelUnit = kernelUnit := by
  have h := H.comm 1
  simp only [HomologicalComplex.id_f, HomologicalComplex.zero_f_apply, add_zero] at h
  exact (ConcreteCategory.congr_hom h kernelUnit).symm

end AlgebraNormalizationKernelValueTests
