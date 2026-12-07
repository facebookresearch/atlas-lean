/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.LocalizationPiKernel
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Localization.BaseChange

/-! The scalar extension `ℤ × ℤ[1/2]` is faithfully flat, but its native tensor-to-product
comparison is not injective on the family of cyclic modules of orders `2^(i+1)`. The
obstruction lies entirely in the localization summand. -/

public section

open scoped TensorProduct

namespace TensorProduct

private theorem flat_prod {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [Module.Flat R L] : Module.Flat R (R × L) := by
  apply Module.Flat.iff_lTensor_injectiveₛ.mpr
  intro P _ _ N
  let e := prodLeft R R R L N
  let e' := prodLeft R R R L P
  have h (z : (R × L) ⊗[R] N) : e' (N.subtype.lTensor (R × L) z) =
      (N.subtype.lTensor R (e z).1, N.subtype.lTensor L (e z).2) := by
    induction z with
    | tmul b x => rfl
    | add x y hx hy => simp only [map_add, Prod.fst_add, Prod.snd_add, hx, hy, Prod.mk_add_mk]
  have hinjR : Function.Injective (N.subtype.lTensor R) :=
    Module.Flat.iff_lTensor_injectiveₛ.mp (inferInstance : Module.Flat R R) N
  have hinjL : Function.Injective (N.subtype.lTensor L) :=
    Module.Flat.iff_lTensor_injectiveₛ.mp (inferInstance : Module.Flat R L) N
  intro x y hxy
  have heq := congrArg e' hxy
  rw [h, h] at heq
  exact e.injective (Prod.ext (hinjR (congrArg Prod.fst heq)) (hinjL (congrArg Prod.snd heq)))

private theorem faithfullyFlat_prod {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    [Module.Flat R L] : Module.FaithfullyFlat R (R × L) := by
  apply (Module.FaithfullyFlat.iff_flat_and_lTensor_reflects_triviality R (R × L)).mpr
  refine ⟨flat_prod, fun N _ _ h ↦ ?_⟩
  let _ := h
  refine ⟨fun x y ↦ (TensorProduct.lid R N).symm.injective ?_⟩
  let e := prodLeft R R R L N
  have he : e.symm ((TensorProduct.lid R N).symm x, 0) =
      e.symm ((TensorProduct.lid R N).symm y, 0) := Subsingleton.elim _ _
  exact congrArg Prod.fst (e.symm.injective he)

private abbrev PowTwo := Submonoid.powers (2 : ℤ)
private abbrev AwayTwo := Localization PowTwo

local instance : Module ℤ (Localization (Submonoid.powers (2 : ℤ))) :=
  OreLocalization.instModuleOfIsScalarTower
    (R₀ := ℤ) (R := ℤ) (X := ℤ) (S := Submonoid.powers (2 : ℤ))

local instance : Module ℤ (ℤ × Localization (Submonoid.powers (2 : ℤ))) := Prod.instModule

local instance : Module ℤ (∀ i : ℕ, ZMod (2 ^ (i + 1))) :=
  Pi.module ℕ (fun i ↦ ZMod (2 ^ (i + 1))) ℤ

private abbrev CyclicTwo (i : ℕ) := ZMod (2 ^ (i + 1))
private abbrev generators : ∀ i, CyclicTwo i := fun _ ↦ 1

private theorem generator_torsion (j i : ℕ) :
    (2 : ℤ) ^ j • (1 : CyclicTwo i) = 0 ↔ i + 1 ≤ j := by
  rw [zsmul_eq_mul, mul_one]
  change (((((2 : ℕ) : ℤ) ^ j : ℤ) : CyclicTwo i) = 0) ↔ i + 1 ≤ j
  rw [← Int.natCast_pow, Int.cast_natCast, ZMod.natCast_eq_zero_iff]
  exact Nat.pow_dvd_pow_iff_le_right (by decide : 1 < (2 : ℕ))

/-- The integer algebra `ℤ × ℤ[1/2]` is faithfully flat, but for the dependent family
`i ↦ ZMod (2^(i+1))` the original `piRightHom` is not injective. -/
theorem faithfullyFlat_noninjective_piRightHom_intProdAwayTwo :
    Module.FaithfullyFlat ℤ (ℤ × Localization (Submonoid.powers (2 : ℤ))) ∧
      ¬Function.Injective (piRightHom ℤ ℤ (ℤ × Localization (Submonoid.powers (2 : ℤ)))
        (fun i : ℕ ↦ ZMod (2 ^ (i + 1)))) := by
  let _ : Module.Flat ℤ AwayTwo := IsLocalization.flat AwayTwo PowTwo
  refine ⟨faithfullyFlat_prod, ?_⟩
  let z : (ℤ × AwayTwo) ⊗[ℤ] (∀ i, CyclicTwo i) := ((0, 1) : ℤ × AwayTwo) ⊗ₜ[ℤ] generators
  have hOne : Localization.mk (1 : ℤ) (1 : PowTwo) = (1 : AwayTwo) := by
    rw [Localization.mk_one_eq_algebraMap, map_one]
  have hnonzero : z ≠ 0 := by
    intro hz
    have hs := congrArg (fun x ↦ (prodLeft ℤ ℤ ℤ AwayTwo (∀ i, CyclicTwo i) x).2) hz
    simp only [z, prodLeft_tmul, map_zero, Prod.snd_zero] at hs
    rw [← hOne] at hs
    obtain ⟨⟨t, j, rfl⟩, ht⟩ := (localization_pi_fraction_eq_zero_iff PowTwo CyclicTwo _ _).mp hs
    exact (Nat.not_succ_le_self j) ((generator_torsion j j).mp (ht j))
  have hkill : piRightHom ℤ ℤ (ℤ × AwayTwo) CyclicTwo z = 0 := by
    funext i
    change ((0, 1) : ℤ × AwayTwo) ⊗ₜ[ℤ] generators i = 0
    apply (prodLeft ℤ ℤ ℤ AwayTwo (CyclicTwo i)).injective
    rw [prodLeft_tmul, zero_tmul, map_zero]
    change (0, (1 : AwayTwo) ⊗ₜ[ℤ] generators i) = (0, 0)
    congr 1
    apply (LocalizedModule.equivTensorProduct PowTwo (CyclicTwo i)).symm.injective
    rw [map_zero, LocalizedModule.equivTensorProduct_symm_apply_tmul_one,
      ← LocalizedModule.zero_mk (1 : PowTwo), LocalizedModule.mk_eq]
    refine ⟨⟨(2 : ℤ) ^ (i + 1), i + 1, rfl⟩, ?_⟩
    simpa only [one_smul, smul_zero, Submonoid.smul_def] using
      (generator_torsion (i + 1) i).mpr le_rfl
  intro hi
  exact hnonzero (hi (hkill.trans (map_zero _).symm))

end TensorProduct
