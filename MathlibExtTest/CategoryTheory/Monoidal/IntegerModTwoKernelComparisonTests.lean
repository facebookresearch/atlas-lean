/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.KernelMultiplicationComparison
import MathlibExt.Algebra.Category.ModuleCat.SurjectiveScalarBaseChange
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Data.ZMod.Basic
private import Mathlib.Tactic

/-!
# Actual mod-two scalar extension of the original integer kernel

The morphism is the native restriction-of-scalars monoidal unit
`ℤ → ℤ/2ℤ`. Its actual kernel is charted by multiplication by two.
Native extension of scalars is additive and monoidal, but its actual kernel
comparison maps a nonzero extended class of two to zero. The extended
ambient morphism is an isomorphism through the actual quotient base-change
chart. The entire extended kernel product is zero, as computed from the
original integer chart and doubling. No preservation, flatness or desired
comparison isomorphism is input.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped TensorProduct ChangeOfRings CategoryTheory.Obj

namespace IntegerModTwoKernelComparisonTests

private abbrev S := ZMod 2
private def ringMap : ℤ →+* S := Int.castRingHom S
private abbrev C := ModuleCat.{0} ℤ
private abbrev D := ModuleCat.{0} S
private abbrev F : C ⥤ D := ModuleCat.extendScalars ringMap
private abbrev G : D ⥤ C := ModuleCat.restrictScalars ringMap
private abbrev A : C := 𝟙_ C
private abbrev T : D := 𝟙_ D
private abbrev B : C := G.obj T
private def epsilon : A ⟶ B := Functor.LaxMonoidal.ε G

private instance extension_additive : F.Additive where
  map_add {X Y} f g := by
    apply ModuleCat.ExtendScalars.hom_ext (f := ringMap)
    intro x
    erw [ModuleCat.ExtendScalars.map_tmul]
    change ((1 : S) ⊗ₜ[ℤ, ringMap] (f.hom x + g.hom x)) =
      (F.map f).hom ((1 : S) ⊗ₜ[ℤ, ringMap] x) +
        (F.map g).hom ((1 : S) ⊗ₜ[ℤ, ringMap] x)
    erw [ModuleCat.ExtendScalars.map_tmul, ModuleCat.ExtendScalars.map_tmul]
    exact TensorProduct.tmul_add _ _ _

private theorem epsilon_apply (n : ℤ) : epsilon.hom n = ringMap n :=
  ModuleCat.restrictScalars_η ringMap n

private theorem epsilon_mul : MonObj.mul (X := A) ≫ epsilon =
    (epsilon ⊗ₘ epsilon) ≫ MonObj.mul (X := B) := IsMonHom.mul_hom epsilon

private def two : A ⟶ A := ModuleCat.ofHom (2 • LinearMap.id)

private theorem two_apply (n : ℤ) : two.hom n = 2 * n := by simp [two]

private theorem two_epsilon : two ≫ epsilon = 0 := by
  ext n
  change epsilon.hom (two.hom n) = 0
  rw [epsilon_apply, two_apply, map_mul]
  norm_num [ringMap]

private theorem exact_two_epsilon : Function.Exact two.hom epsilon.hom := by
  rw [LinearMap.exact_iff, eq_comm]
  ext n
  constructor
  · rintro ⟨m, rfl⟩
    change epsilon.hom (two.hom m) = 0
    rw [epsilon_apply, two_apply, map_mul]
    norm_num [ringMap]
  · intro hn
    change epsilon.hom n = 0 at hn
    have hd : (2 : ℤ) ∣ n := (ZMod.intCast_zmod_eq_zero_iff_dvd n 2).1
      (by simpa only [epsilon_apply, ringMap] using hn)
    obtain ⟨m, hm⟩ := hd
    exact ⟨m, by simpa only [two_apply] using hm.symm⟩

private theorem two_injective : Function.Injective two.hom := by
  intro m n h
  rw [two_apply, two_apply] at h
  exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) h

private def twoKernelFork : KernelFork epsilon := KernelFork.ofι two two_epsilon
private def twoKernelFork_isLimit : IsLimit twoKernelFork :=
  ModuleCat.isLimitKernelFork two epsilon exact_two_epsilon two_injective

private def kernelChart : A ≅ kernel epsilon :=
  (IsLimit.conePointUniqueUpToIso (kernelIsKernel epsilon) twoKernelFork_isLimit).symm

private theorem kernelChart_hom_ι : kernelChart.hom ≫ kernel.ι epsilon = two :=
  IsLimit.conePointUniqueUpToIso_inv_comp (kernelIsKernel epsilon)
    twoKernelFork_isLimit WalkingParallelPair.zero

private def rawTwo : kernel epsilon := kernelChart.hom.hom 1

private theorem rawTwo_ι : (kernel.ι epsilon).hom rawTwo = (2 : ℤ) := by
  have h := congrArg (fun f : A ⟶ A ↦ f.hom 1) kernelChart_hom_ι
  simpa only [rawTwo, ModuleCat.hom_comp, LinearMap.comp_apply, two_apply] using h

private theorem ambient_mul_tmul (a b : ℤ) :
    (MonObj.mul (X := A)).hom (a ⊗ₜ[ℤ] b) = a * b := by
  change (λ_ A).hom.hom (a ⊗ₜ[ℤ] b) = a * b
  simpa only [smul_eq_mul] using
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply (M := A) a b

private theorem kernelChart_mul :
    (kernelChart.hom ⊗ₘ kernelChart.hom) ≫ kernelMul epsilon epsilon_mul =
      MonObj.mul (X := A) ≫ two ≫ kernelChart.hom := by
  apply (cancel_mono (kernel.ι epsilon)).1
  simp only [Category.assoc, kernelMul_ι, tensorHom_comp_tensorHom_assoc,
    kernelChart_hom_ι]
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro a b
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul, ambient_mul_tmul, two_apply]
  ring

private theorem ringMap_surjective : Function.Surjective ringMap := ZMod.intCast_surjective (n := 2)

private theorem mapped_kernel_ideal : (RingHom.ker ringMap).map ringMap =
    RingHom.ker (RingHom.id S) := by
  rw [RingHom.ker_id, Ideal.map_eq_bot_iff_le_ker]
  exact le_rfl

private def sourceUnitIso : F.obj A ≅ T := by
  letI := ringMap.toAlgebra
  exact (AlgebraTensorModule.rid ℤ S S).toModuleIso

private theorem sourceUnitIso_inv_apply (s : S) :
    sourceUnitIso.inv.hom s = s ⊗ₜ[ℤ, ringMap] (1 : ℤ) := by
  letI := ringMap.toAlgebra
  change (AlgebraTensorModule.rid ℤ S S).symm s = _
  exact AlgebraTensorModule.rid_symm_apply ℤ S s

private theorem sourceUnitIso_hom_tmul (s : S) (n : ℤ) :
    sourceUnitIso.hom.hom (s ⊗ₜ[ℤ, ringMap] n) = ringMap n * s := by
  letI := ringMap.toAlgebra
  change AlgebraTensorModule.rid ℤ S S (s ⊗ₜ[ℤ] n) = _
  rw [AlgebraTensorModule.rid_tmul]
  exact RingHom.smul_toAlgebra ringMap n s

private theorem mapped_two_zero : F.map two = 0 := by
  apply ModuleCat.ExtendScalars.hom_ext (f := ringMap)
  intro n
  have hi := (ModuleCat.mono_iff_injective sourceUnitIso.hom).1 (by infer_instance)
  apply hi
  change sourceUnitIso.hom.hom ((F.map two).hom ((1 : S) ⊗ₜ[ℤ, ringMap] n)) =
    sourceUnitIso.hom.hom 0
  rw [map_zero]
  erw [ModuleCat.ExtendScalars.map_tmul]
  rw [sourceUnitIso_hom_tmul, two_apply, map_mul]
  norm_num [ringMap]

private def targetUnitIso : F.obj B ≅ T :=
  ModuleCat.surjectiveScalarBaseChangeIso ℤ S S S ringMap (RingHom.id S) ringMap
    ringMap_surjective (fun s ↦ ⟨s, rfl⟩) mapped_kernel_ideal ≪≫
      ModuleCat.restrictScalarsId'App (RingHom.id S) rfl T

private theorem targetUnitIso_tmul_image (s : S) (r : ℤ) :
    targetUnitIso.hom.hom (s ⊗ₜ[ℤ, ringMap] ringMap r) = ringMap r * s := by
  change (ModuleCat.restrictScalarsId'App (RingHom.id S) rfl T).hom
    ((ModuleCat.surjectiveScalarBaseChangeIso ℤ S S S ringMap (RingHom.id S) ringMap
      ringMap_surjective (fun s ↦ ⟨s, rfl⟩) mapped_kernel_ideal).hom
        (s ⊗ₜ[ℤ, ringMap] ringMap r)) = _
  rw [ModuleCat.restrictScalarsId'App_hom_apply,
    ModuleCat.surjectiveScalarBaseChangeIso_hom_tmul_image]

private theorem mapped_epsilon_unit : F.map epsilon ≫ targetUnitIso.hom = sourceUnitIso.hom := by
  apply (cancel_epi sourceUnitIso.inv).1
  simp only [Category.assoc, Iso.inv_hom_id]
  ext s
  change targetUnitIso.hom.hom ((F.map epsilon).hom (sourceUnitIso.inv.hom s)) = s
  rw [sourceUnitIso_inv_apply]
  erw [ModuleCat.ExtendScalars.map_tmul, epsilon_apply, targetUnitIso_tmul_image]
  simp only [map_one, one_mul]

private instance mapped_epsilon_isIso : IsIso (F.map epsilon) := by
  have h : IsIso (F.map epsilon ≫ targetUnitIso.hom) := by
    rw [mapped_epsilon_unit]
    infer_instance
  letI := h
  exact IsIso.of_isIso_comp_right _ targetUnitIso.hom

private theorem target_kernel_zero : IsZero (kernel (F.map epsilon)) :=
  isZero_kernel_of_mono (F.map epsilon)

private def generatorMap : T ⟶ F.obj (kernel epsilon) :=
  sourceUnitIso.inv ≫ F.map kernelChart.hom

private instance generatorMap_isIso : IsIso generatorMap := by
  dsimp only [generatorMap]
  infer_instance

private def extendedTwo : F.obj (kernel epsilon) := generatorMap.hom 1

private theorem extendedTwo_tmul : extendedTwo = (1 : S) ⊗ₜ[ℤ, ringMap] rawTwo := by
  change (F.map kernelChart.hom).hom (sourceUnitIso.inv.hom 1) = _
  rw [sourceUnitIso_inv_apply]
  exact ModuleCat.ExtendScalars.map_tmul ringMap kernelChart.hom 1 1

private theorem extendedTwo_ne_zero : extendedTwo ≠ 0 := by
  intro h
  have hi := (ModuleCat.mono_iff_injective generatorMap).1 (by infer_instance)
  have h₁ : (1 : S) = 0 := hi (by simpa only [extendedTwo, map_zero] using h)
  exact one_ne_zero h₁

private def extendedKernelMul :
    F.obj (kernel epsilon) ⊗ F.obj (kernel epsilon) ⟶ F.obj (kernel epsilon) :=
  Functor.LaxMonoidal.μ F (kernel epsilon) (kernel epsilon) ≫
    F.map (kernelMul epsilon epsilon_mul)

private theorem extendedKernelMul_eq_zero : extendedKernelMul = 0 := by
  have h : ((F.map kernelChart.hom) ⊗ₘ (F.map kernelChart.hom)) ≫
      extendedKernelMul = 0 := by
    dsimp only [extendedKernelMul]
    calc
      ((F.map kernelChart.hom) ⊗ₘ (F.map kernelChart.hom)) ≫
          Functor.LaxMonoidal.μ F (kernel epsilon) (kernel epsilon) ≫
          F.map (kernelMul epsilon epsilon_mul) =
        Functor.LaxMonoidal.μ F A A ≫ F.map (kernelChart.hom ⊗ₘ kernelChart.hom) ≫
          F.map (kernelMul epsilon epsilon_mul) :=
        Functor.LaxMonoidal.μ_natural_assoc F kernelChart.hom kernelChart.hom
          (F.map (kernelMul epsilon epsilon_mul))
      _ = Functor.LaxMonoidal.μ F A A ≫ F.map
          ((kernelChart.hom ⊗ₘ kernelChart.hom) ≫ kernelMul epsilon epsilon_mul) := by
        rw [F.map_comp]
      _ = 0 := by
        rw [kernelChart_mul]
        simp only [F.map_comp, mapped_two_zero, comp_zero, zero_comp]
  exact (cancel_epi ((F.map kernelChart.hom) ⊗ₘ (F.map kernelChart.hom))).1
    (by simpa only [comp_zero] using h)

private theorem extendedTwo_square_zero :
    extendedKernelMul.hom (extendedTwo ⊗ₜ[S] extendedTwo) = 0 := by
  rw [extendedKernelMul_eq_zero]

private theorem comparison_zero : kernelComparison epsilon F = 0 :=
  target_kernel_zero.eq_of_tgt _ _

private theorem extendedTwo_killed : (kernelComparison epsilon F).hom extendedTwo = 0 := by
  simpa only [comparison_zero] using (rfl : (0 : F.obj (kernel epsilon) ⟶
    kernel (F.map epsilon)).hom extendedTwo = 0)

private theorem comparison_not_mono : ¬ Mono (kernelComparison epsilon F) := by
  intro h
  letI := h
  have hi := (ModuleCat.mono_iff_injective (kernelComparison epsilon F)).1 h
  exact extendedTwo_ne_zero (hi (by simpa only [map_zero] using extendedTwo_killed))

private theorem comparison_not_isIso : ¬ IsIso (kernelComparison epsilon F) := by
  intro h
  letI := h
  exact comparison_not_mono (by infer_instance)

private theorem not_preserves_kernel : ¬ PreservesLimit (parallelPair epsilon 0) F := by
  intro h
  letI := h
  exact comparison_not_isIso (by infer_instance)

example : (kernel.ι epsilon).hom rawTwo = (2 : ℤ) := rawTwo_ι

example : extendedTwo ≠ 0 := extendedTwo_ne_zero

example : extendedKernelMul = 0 := extendedKernelMul_eq_zero

example : extendedKernelMul.hom (extendedTwo ⊗ₜ[S] extendedTwo) = 0 :=
  extendedTwo_square_zero

example : IsZero (kernel (F.map epsilon)) := target_kernel_zero

example : (kernelComparison epsilon F).hom extendedTwo = 0 := extendedTwo_killed

example : ¬ Mono (kernelComparison epsilon F) := comparison_not_mono

example : ¬ IsIso (kernelComparison epsilon F) := comparison_not_isIso

example : ¬ PreservesLimit (parallelPair epsilon 0) F := not_preserves_kernel

example : extendedKernelMul ≫ kernelComparison epsilon F =
    ((kernelComparison epsilon F) ⊗ₘ (kernelComparison epsilon F)) ≫
      kernelMul (F.map epsilon) (map_kernelMul_condition F epsilon epsilon_mul) :=
  kernelMul_kernelComparison F epsilon epsilon_mul

end IntegerModTwoKernelComparisonTests
