/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.FaithfullyFlatPiCounterexample
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.Localization.BaseChange

/-! The two projections of the tensor product distinguish the summand carrying the
obstruction, even though the actual product comparison kills the whole tensor. -/

open scoped TensorProduct

noncomputable section

namespace FaithfullyFlatPiCounterexampleTests

private abbrev S := Submonoid.powers (2 : ℤ)
private abbrev L := Localization S

local instance : Module ℤ L :=
  OreLocalization.instModuleOfIsScalarTower (R₀ := ℤ) (R := ℤ) (X := ℤ) (S := S)
local instance : Module ℤ (ℤ × L) := Prod.instModule
local instance : Module ℤ (∀ i : ℕ, ZMod (2 ^ (i + 1))) :=
  Pi.module ℕ (fun i ↦ ZMod (2 ^ (i + 1))) ℤ

private abbrev B := ℤ × L
private abbrev C (i : ℕ) := ZMod (2 ^ (i + 1))
private abbrev X := ∀ i, C i
private abbrev compare := TensorProduct.piRightHom ℤ ℤ B C
private def negativeGenerators : X := fun _ ↦ -1

private def fromLocalizedSummand : B ⊗[ℤ] X :=
  (TensorProduct.prodLeft ℤ ℤ ℤ L X).symm (0, (1 : L) ⊗ₜ[ℤ] negativeGenerators)

private theorem fromLocalizedSummand_tmul :
    fromLocalizedSummand = ((0, 1) : B) ⊗ₜ[ℤ] negativeGenerators := by
  apply (TensorProduct.prodLeft ℤ ℤ ℤ L X).injective
  rw [fromLocalizedSummand, LinearEquiv.apply_symm_apply, TensorProduct.prodLeft_tmul,
    TensorProduct.zero_tmul]

example : (TensorProduct.lid ℤ X)
    (TensorProduct.prodLeft ℤ ℤ ℤ L X fromLocalizedSummand).1 = 0 := by
  rw [fromLocalizedSummand, LinearEquiv.apply_symm_apply, map_zero]

private theorem killed_iff (j i : ℕ) :
    (2 : ℤ) ^ j • negativeGenerators i = 0 ↔ i + 1 ≤ j := by
  change (2 : ℤ) ^ j • (-(1 : C i)) = 0 ↔ _
  rw [smul_neg, neg_eq_zero, zsmul_eq_mul, mul_one]
  change (((((2 : ℕ) : ℤ) ^ j : ℤ) : C i) = 0) ↔ i + 1 ≤ j
  rw [← Int.natCast_pow, Int.cast_natCast, ZMod.natCast_eq_zero_iff]
  exact Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))

-- The localization projection is nonzero by the native equality of module fractions.
private theorem localized_summand_nonzero : (1 : L) ⊗ₜ[ℤ] negativeGenerators ≠ 0 := by
  intro h
  have he := congrArg (LocalizedModule.equivTensorProduct S X).symm h
  rw [map_zero, LocalizedModule.equivTensorProduct_symm_apply_tmul_one,
    ← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq] at he
  obtain ⟨⟨s, j, rfl⟩, hj⟩ := he
  have hj' : (2 : ℤ) ^ j • negativeGenerators j = 0 := by
    simpa only [one_smul, smul_zero, Submonoid.smul_def, Pi.smul_apply, Pi.zero_apply] using
      congrFun hj j
  exact (Nat.not_succ_le_self j) ((killed_iff j j).mp hj')

example : fromLocalizedSummand ≠ 0 := by
  intro h
  have he := congrArg (TensorProduct.prodLeft ℤ ℤ ℤ L X) h
  rw [fromLocalizedSummand, LinearEquiv.apply_symm_apply, map_zero] at he
  exact localized_summand_nonzero (congrArg Prod.snd he)

private theorem coordinate_zero (i : ℕ) : (1 : L) ⊗ₜ[ℤ] negativeGenerators i = 0 := by
  apply (LocalizedModule.equivTensorProduct S (C i)).symm.injective
  rw [map_zero, LocalizedModule.equivTensorProduct_symm_apply_tmul_one,
    ← LocalizedModule.zero_mk (1 : S), LocalizedModule.mk_eq]
  refine ⟨⟨(2 : ℤ) ^ (i + 1), i + 1, rfl⟩, ?_⟩
  simpa only [one_smul, smul_zero, Submonoid.smul_def] using (killed_iff (i + 1) i).mpr le_rfl

-- Both projections of each actual comparison component vanish, for separate reasons.
example (i : ℕ) : compare fromLocalizedSummand i = 0 := by
  apply (TensorProduct.prodLeft ℤ ℤ ℤ L (C i)).injective
  rw [fromLocalizedSummand_tmul, TensorProduct.piRightHom_tmul, TensorProduct.prodLeft_tmul,
    TensorProduct.zero_tmul, coordinate_zero, map_zero]
  rfl

example : Module.FaithfullyFlat ℤ B ∧ ¬Function.Injective compare :=
  TensorProduct.faithfullyFlat_noninjective_piRightHom_intProdAwayTwo

end FaithfullyFlatPiCounterexampleTests
