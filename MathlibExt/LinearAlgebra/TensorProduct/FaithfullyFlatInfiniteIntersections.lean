/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FlatInfiniteIntersections
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-!
# Faithfully flat scalar extension can fail to preserve infinite intersections

Adjoining the integer factor makes the coefficient algebra `ℤ × ℚ` faithfully flat.
The rational component still carries a tensor in the image of every congruence
subalgebra but not in the image of their common diagonal.
-/

@[expose] public section

open scoped TensorProduct

namespace Subalgebra

private abbrev B := ℤ × ℚ
private abbrev A := ℤ × ℤ

private theorem coefficient_flat : Module.Flat ℤ B := by
  let _ : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  apply Module.Flat.iff_lTensor_preserves_injective_linearMap.mpr
  intro M N _ _ _ _ f hf
  let eM := TensorProduct.prodLeft ℤ ℤ ℤ ℚ M
  let eN := TensorProduct.prodLeft ℤ ℤ ℤ ℚ N
  have hcomp : eN.toLinearMap.comp (f.lTensor B) =
      (LinearMap.prodMap (f.lTensor ℤ) (f.lTensor ℚ)).comp eM.toLinearMap := by
    apply TensorProduct.ext'
    intro b m
    rcases b with ⟨a, q⟩
    simp only [eM, eN, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.lTensor_tmul,
      TensorProduct.prodLeft_tmul, LinearMap.prodMap_apply]
  intro x y hxy
  have h := DFunLike.congr_fun hcomp x
  have k := DFunLike.congr_fun hcomp y
  have hk := h.symm.trans ((congrArg eN hxy).trans k)
  apply eM.injective
  exact Prod.ext
    (Module.Flat.lTensor_preserves_injective_linearMap f hf (congrArg Prod.fst hk))
    (Module.Flat.lTensor_preserves_injective_linearMap f hf (congrArg Prod.snd hk))

/-- The coefficient algebra `ℤ × ℚ` is faithfully flat over `ℤ`. The first component
splits the inclusion of the integer summand as a module map even after tensoring. -/
theorem intRat_faithfullyFlat : Module.FaithfullyFlat ℤ (ℤ × ℚ) := by
  apply (Module.FaithfullyFlat.iff_flat_and_lTensor_faithful ℤ B).mpr
  refine ⟨coefficient_flat, ?_⟩
  intro N _ _ hN
  let i := LinearMap.inl ℤ ℤ ℚ
  let p := LinearMap.fst ℤ ℤ ℚ
  have hsplit : (p.rTensor N).comp (i.rTensor N) = LinearMap.id := by
    rw [← LinearMap.rTensor_comp, show p.comp i = LinearMap.id from rfl, LinearMap.rTensor_id]
  have hinj : Function.Injective (i.rTensor N) :=
    Function.LeftInverse.injective (fun z ↦ DFunLike.congr_fun hsplit z)
  exact (hinj.comp (TensorProduct.lid ℤ N).symm.injective).nontrivial

private abbrev ratProductInclusion (S : Subalgebra ℤ A) :=
  Algebra.TensorProduct.map (AlgHom.id B B) S.val

private abbrev first : A →ₐ[ℤ] ℤ := AlgHom.fst ℤ ℤ ℤ
private abbrev second : A →ₐ[ℤ] ℤ := AlgHom.snd ℤ ℤ ℤ

private def read (p : A →ₐ[ℤ] ℤ) : B ⊗[ℤ] A →ₐ[B] B :=
  (Algebra.TensorProduct.rid ℤ B B).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id B B) p)

/-- In the faithfully flat coefficient algebra `ℤ × ℚ`, the tensor `(0,1) ⊗ (1,0)` lies in
all the individual congruence tensor images, but not in the tensor image of their intersection. -/
theorem faithfullyFlat_tensor_intersection_counterexample :
    (((0, 1) : ℤ × ℚ) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ)) ∈
        (⨅ n : ℕ, (Algebra.TensorProduct.map
          (AlgHom.id (ℤ × ℚ) (ℤ × ℚ)) (powTwoCongruence n).val).range) ∧
      (((0, 1) : ℤ × ℚ) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ)) ∉
        (Algebra.TensorProduct.map
          (AlgHom.id (ℤ × ℚ) (ℤ × ℚ)) (⨅ n : ℕ, powTwoCongruence n).val).range := by
  refine ⟨Algebra.mem_iInf.mpr fun n ↦ ?_, ?_⟩
  · have hm : (((2 : ℤ) ^ n, 0) : A) ∈ powTwoCongruence n := by
      change (((2 : ℤ) ^ n : ℤ) : ZMod (2 ^ n)) = ((0 : ℤ) : ZMod (2 ^ n))
      rw [Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat]
    refine ⟨((0, ((2 : ℚ) ^ n)⁻¹) : B) ⊗ₜ[ℤ] ⟨((2 : ℤ) ^ n, 0), hm⟩, ?_⟩
    change ((0, ((2 : ℚ) ^ n)⁻¹) : B) ⊗ₜ[ℤ] (((2 : ℤ) ^ n, 0) : A) = _
    have hs : (((2 : ℤ) ^ n, 0) : A) = (2 : ℤ) ^ n • ((1, 0) : A) := by simp
    rw [hs, TensorProduct.tmul_smul]
    have hc : (2 : ℤ) ^ n • ((0, ((2 : ℚ) ^ n)⁻¹) : B) = (0, 1) := by
      apply Prod.ext
      · change (2 : ℤ) ^ n • (0 : ℤ) = 0
        exact smul_zero _
      · change (2 : ℤ) ^ n • ((2 : ℚ) ^ n)⁻¹ = (1 : ℚ)
        rw [Algebra.smul_def, map_pow, map_ofNat, mul_inv_cancel₀ (pow_ne_zero _ (by decide))]
    exact congrArg (fun b : B ↦ b ⊗ₜ[ℤ] ((1, 0) : A)) hc
  · rw [iInf_powTwoCongruence]
    rintro ⟨z, hz⟩
    have diagonal_reads (w : B ⊗[ℤ] first.equalizer second) :
        read first (ratProductInclusion _ w) = read second (ratProductInclusion _ w) := by
      induction w using TensorProduct.inductionOn with
      | tmul b a => exact congrArg (fun k : ℤ ↦ k • b) a.property
      | add x y hx hy => simp only [map_add, hx, hy]
    have h := diagonal_reads z
    change ratProductInclusion _ z = _ at hz
    rw [hz] at h
    change (1 : ℤ) • ((0, 1) : B) = (0 : ℤ) • ((0, 1) : B) at h
    rw [one_smul, zero_smul] at h
    exact one_ne_zero (congrArg Prod.snd h)

end Subalgebra
