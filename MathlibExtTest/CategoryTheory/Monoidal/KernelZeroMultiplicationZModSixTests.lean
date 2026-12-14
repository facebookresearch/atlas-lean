/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.KernelMultiplicationOfMaps
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Data.ZMod.Basic
private import Mathlib.Tactic

/-!
# A nonzero torsion module with specified zero multiplication

The original module is ZMod 6 over the integers. Its specified zero product
has no left unit. The kernel of its zero endomorphism is nonzero,
and receives the specified zero product without any monoid structure.

The actual coefficient map is multiplication by two. Its native kernel map
kills the nonzero original coefficient-three input and is not monic. It
preserves the specified products without a unit or a flatness input.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace MathlibExtTest.KernelZeroMultiplication

private abbrev C := ModuleCat.{0} ℤ
private abbrev M : C := ModuleCat.of ℤ (ZMod 6)
private abbrev μ : M ⊗ M ⟶ M := 0
private abbrev ε : M ⟶ M := 0
private abbrev K : C := kernel ε
private abbrev inclusion : K ⟶ M := kernel.ι ε

private def original : M ⟶ K := kernel.lift ε (𝟙 M) (by simp only [ε, comp_zero])

@[reassoc]
private lemma original_inclusion : original ≫ inclusion = 𝟙 M := kernel.lift_ι _ _ _

private lemma original_ne_zero : original ≠ 0 := by
  intro h
  have hi := original_inclusion
  rw [h, zero_comp] at hi
  have hx := congrArg (fun f : M ⟶ M ↦ f.hom (1 : ZMod 6)) hi
  norm_num at hx

private lemma no_left_unit :
    ¬ ∃ η : 𝟙_ C ⟶ M, (η ⊗ₘ (𝟙 M)) ≫ μ = (λ_ M).hom := by
  rintro ⟨η, hη⟩
  have hz : (λ_ M).hom = 0 := by simpa only [μ, comp_zero] using hη.symm
  have hi := (λ_ M).inv ≫= hz
  simp only [Iso.inv_hom_id, comp_zero] at hi
  have hx := congrArg (fun f : M ⟶ M ↦ f.hom (1 : ZMod 6)) hi
  norm_num at hx

private lemma original_three_ne_zero : (3 : ℤ) • original ≠ 0 := by
  intro h
  have hi : ((3 : ℤ) • original) ≫ inclusion = (3 : ℤ) • (𝟙 M) := by
    rw [Linear.smul_comp, original_inclusion]
  have hz : (3 : ℤ) • (𝟙 M) = 0 := by simpa only [h, zero_comp] using hi.symm
  have hx := congrArg (fun f : M ⟶ M ↦ f.hom (1 : ZMod 6)) hz
  norm_num [ModuleCat.hom_smul, LinearMap.smul_apply, zsmul_eq_mul] at hx

private def twice : M ⟶ M := ModuleCat.ofHom ((2 : ℤ) • LinearMap.id)

private def coefficient : K ⟶ K := kernel.map ε ε twice (𝟙 M) (by
  simp only [ε, comp_zero, zero_comp])

@[reassoc]
private lemma original_coefficient_inclusion : original ≫ coefficient ≫ inclusion = twice := by
  simp only [coefficient, Category.assoc, kernel.lift_ι, original_inclusion_assoc,
    Category.id_comp]

private lemma three_twice : (3 : ℤ) • twice = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  simp only [twice, ModuleCat.hom_smul, ModuleCat.hom_ofHom, LinearMap.smul_apply,
    LinearMap.id_apply, ModuleCat.hom_zero, LinearMap.zero_apply]
  norm_num [smul_smul, zsmul_eq_mul]

private lemma original_three_coefficient_zero : ((3 : ℤ) • original) ≫ coefficient = 0 := by
  apply (cancel_mono inclusion).1
  rw [Category.assoc, Linear.smul_comp, original_coefficient_inclusion]
  simp only [three_twice, zero_comp]

private lemma coefficient_not_mono : ¬ Mono coefficient := by
  intro h
  letI := h
  have hz : (3 : ℤ) • original = 0 := (cancel_mono coefficient).1
    (by simp only [original_three_coefficient_zero, zero_comp])
  exact original_three_ne_zero hz

private lemma multiplication_compatible : μ ≫ ε = (ε ⊗ₘ ε) ≫ μ := by
  simp only [μ, ε, comp_zero, zero_comp]

private abbrev product : K ⊗ K ⟶ K :=
  CategoryTheory.MonoidalCategory.kernelMulOf μ μ ε multiplication_compatible

example : original ≠ 0 := original_ne_zero

example : ¬ ∃ η : 𝟙_ C ⟶ M, (η ⊗ₘ (𝟙 M)) ≫ μ = (λ_ M).hom := no_left_unit

example : product = 0 :=
  CategoryTheory.MonoidalCategory.kernelMulOf_zero μ ε multiplication_compatible

example : product ≫ coefficient = (coefficient ⊗ₘ coefficient) ≫ product :=
  CategoryTheory.MonoidalCategory.kernelMulOf_map μ μ μ μ ε ε
    multiplication_compatible multiplication_compatible twice (𝟙 M)
    (by simp only [ε, comp_zero, zero_comp]) (by simp only [μ, comp_zero, zero_comp])

example : (3 : ℤ) • original ≠ 0 := original_three_ne_zero

example : (original ≫ coefficient ≫ inclusion).hom (1 : ZMod 6) = 2 := by
  simp only [original_coefficient_inclusion, twice, ModuleCat.hom_ofHom,
    LinearMap.smul_apply, LinearMap.id_apply]
  norm_num [zsmul_eq_mul]

example : ((3 : ℤ) • original) ≫ coefficient = 0 := original_three_coefficient_zero

example : ¬ Mono coefficient := coefficient_not_mono

end MathlibExtTest.KernelZeroMultiplication
