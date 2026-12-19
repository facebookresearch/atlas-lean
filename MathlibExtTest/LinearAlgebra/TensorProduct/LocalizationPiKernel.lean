/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.LocalizationPiKernel
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Flat.Localization

/-! Inverting `2` kills each cyclic factor of order `2^(i+1)`, but it does not kill the
family of generators in the product. This gives a nonzero tensor in the kernel. -/

open scoped TensorProduct

namespace LocalizationPiKernelTest

private abbrev S := Submonoid.powers (2 : ℤ)
private abbrev A := Localization S
local instance : Module ℤ A :=
  OreLocalization.instModuleOfIsScalarTower (R₀ := ℤ) (R := ℤ) (X := ℤ) (S := S)

local instance : IsScalarTower ℤ A A where
  smul_assoc n a b := by
    change (n • a) * b = n • (a * b)
    simp only [zsmul_eq_mul, mul_assoc]

private abbrev M (i : ℕ) := ZMod (2 ^ (i + 1))
private abbrev generators : ∀ i, M i := fun _ ↦ 1

private theorem generator_smul_eq_zero (j i : ℕ) :
    (2 : ℤ) ^ j • (1 : M i) = 0 ↔ i + 1 ≤ j := by
  rw [zsmul_eq_mul, mul_one]
  change (((((2 : ℕ) : ℤ) ^ j : ℤ) : M i) = 0) ↔ i + 1 ≤ j
  rw [← Int.natCast_pow, Int.cast_natCast, ZMod.natCast_eq_zero_iff]
  exact Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))

private theorem kills_coordinate (i : ℕ) :
    (⟨(2 : ℤ) ^ (i + 1), ⟨i + 1, rfl⟩⟩ : S) • generators i = 0 :=
  (generator_smul_eq_zero (i + 1) i).2 le_rfl

private theorem no_common_annihilator (t : S) : t • generators ≠ 0 := by
  obtain ⟨t, j, rfl⟩ := t
  intro h
  have hj : (2 : ℤ) ^ j • (1 : M j) = 0 := congrFun h j
  exact (Nat.not_succ_le_self j) ((generator_smul_eq_zero j j).1 hj)

private noncomputable def witness : A ⊗[ℤ] (∀ i, M i) :=
  (1 : A) ⊗ₜ[ℤ] generators

private theorem witness_image : TensorProduct.piRightHom ℤ A A M witness = 0 := by
  funext i
  rw [witness, TensorProduct.piRightHom_tmul]
  apply (LocalizedModule.equivTensorProduct S (M i)).symm.injective
  change (LocalizedModule.equivTensorProduct S (M i)).symm (1 ⊗ₜ[ℤ] generators i) =
    (LocalizedModule.equivTensorProduct S (M i)).symm 0
  rw [map_zero, LocalizedModule.equivTensorProduct_symm_apply_tmul_one,
    ← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq]
  exact ⟨⟨(2 : ℤ) ^ (i + 1), ⟨i + 1, rfl⟩⟩, by simpa using kills_coordinate i⟩

private theorem witness_nonzero : witness ≠ 0 := by
  intro h
  let e := (LocalizedModule.equivTensorProduct S (∀ i, M i)).symm
  have hz := congrArg (fun z : A ⊗[ℤ] (∀ i, M i) ↦ e z) h
  change (LocalizedModule.equivTensorProduct S _).symm witness =
    (LocalizedModule.equivTensorProduct S _).symm 0 at hz
  rw [witness, map_zero, LocalizedModule.equivTensorProduct_symm_apply_tmul_one,
    ← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at hz
  obtain ⟨t, ht⟩ := hz
  exact no_common_annihilator t (by simpa using ht)

private theorem flat_counterexample :
    Module.Flat ℤ A ∧ ¬ Function.Injective (TensorProduct.piRightHom ℤ A A M) := by
  refine ⟨IsLocalization.flat A S, fun h ↦ witness_nonzero (h ?_)⟩
  rw [witness_image, map_zero]

private theorem criterion_test : ¬ Function.Injective (TensorProduct.piRightHom ℤ A A M) := by
  rw [TensorProduct.injective_piRightHom_localization_iff]
  intro h
  obtain ⟨t, ht⟩ := h generators (fun i ↦ ⟨_, kills_coordinate i⟩)
  exact no_common_annihilator t (funext ht)

end LocalizationPiKernelTest
