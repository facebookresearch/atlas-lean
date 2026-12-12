/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Flat scalar extension can fail to preserve an infinite subalgebra intersection

The subalgebra of integer pairs congruent modulo `2^n` has a tensor image over
`ℚ` containing the first coordinate idempotent. The intersection is the diagonal
subalgebra, whose tensor image has equal first and second projections.
-/

@[expose] public section

open scoped TensorProduct

namespace Subalgebra

private abbrev first : ℤ × ℤ →ₐ[ℤ] ℤ := AlgHom.fst ℤ ℤ ℤ
private abbrev second : ℤ × ℤ →ₐ[ℤ] ℤ := AlgHom.snd ℤ ℤ ℤ

/-- Integer pairs whose coordinates agree modulo `2^n` form a subalgebra. -/
def powTwoCongruence (n : ℕ) : Subalgebra ℤ (ℤ × ℤ) :=
  ((Algebra.ofId ℤ (ZMod (2 ^ n))).comp (AlgHom.fst ℤ ℤ ℤ)).equalizer
    ((Algebra.ofId ℤ (ZMod (2 ^ n))).comp (AlgHom.snd ℤ ℤ ℤ))

/-- The intersection of all the power-of-two congruence subalgebras is the diagonal. -/
theorem iInf_powTwoCongruence :
    (⨅ n : ℕ, powTwoCongruence n) =
      (AlgHom.fst ℤ ℤ ℤ).equalizer (AlgHom.snd ℤ ℤ ℤ) := by
  ext a
  rw [Algebra.mem_iInf]
  change (∀ n : ℕ, (a.1 : ZMod (2 ^ n)) = (a.2 : ZMod (2 ^ n))) ↔ a.1 = a.2
  refine ⟨fun h ↦ ?_, fun h n ↦ congrArg (fun x : ℤ ↦ (x : ZMod (2 ^ n))) h⟩
  let d := (a.2 - a.1).natAbs
  by_contra hne
  have hd : 0 < d := Int.natAbs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hdiv : (2 ^ d : ℕ) ∣ d := by
    have h' := (ZMod.intCast_eq_intCast_iff_dvd_sub a.1 a.2 (2 ^ d)).mp (h d)
    simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h'
  exact (show d < 2 ^ d from Nat.lt_two_pow_self).not_ge (Nat.le_of_dvd hd hdiv)

private abbrev tensorInclusion (S : Subalgebra ℤ (ℤ × ℤ)) :=
  Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) S.val

private def point (p : ℤ × ℤ →ₐ[ℤ] ℤ) : ℚ ⊗[ℤ] (ℤ × ℤ) →ₐ[ℚ] ℚ :=
  (Algebra.TensorProduct.rid ℤ ℚ ℚ).toAlgHom.comp
    (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) p)

/-- Although `ℚ` is flat over `ℤ`, the tensor `1 ⊗ (1,0)` lies in the tensor image of every
power-of-two congruence subalgebra but not in the tensor image of their intersection. -/
theorem flat_tensor_intersection_counterexample :
    Module.Flat ℤ ℚ ∧
      ((1 : ℚ) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ)) ∈
        (⨅ n : ℕ, (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) (powTwoCongruence n).val).range) ∧
      ((1 : ℚ) ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ)) ∉
        (Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) (⨅ n : ℕ, powTwoCongruence n).val).range := by
  refine ⟨IsLocalization.flat ℚ (nonZeroDivisors ℤ), Algebra.mem_iInf.mpr fun n ↦ ?_, ?_⟩
  · have hm : (((2 : ℤ) ^ n, 0) : ℤ × ℤ) ∈ powTwoCongruence n := by
      change (((2 : ℤ) ^ n : ℤ) : ZMod (2 ^ n)) = ((0 : ℤ) : ZMod (2 ^ n))
      rw [Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow, Nat.cast_ofNat]
    refine ⟨((2 : ℚ) ^ n)⁻¹ ⊗ₜ[ℤ] ⟨((2 : ℤ) ^ n, 0), hm⟩, ?_⟩
    change ((2 : ℚ) ^ n)⁻¹ ⊗ₜ[ℤ] (((2 : ℤ) ^ n, 0) : ℤ × ℤ) = _
    have hs : (((2 : ℤ) ^ n, 0) : ℤ × ℤ) = (2 : ℤ) ^ n • ((1, 0) : ℤ × ℤ) := by
      simp
    rw [hs, TensorProduct.tmul_smul]
    have hc : (2 : ℤ) ^ n • ((2 : ℚ) ^ n)⁻¹ = (1 : ℚ) := by
      rw [Algebra.smul_def, map_pow, map_ofNat, mul_inv_cancel₀ (pow_ne_zero _ (by decide))]
    exact congrArg (fun x : ℚ ↦ x ⊗ₜ[ℤ] ((1, 0) : ℤ × ℤ)) hc
  · rw [iInf_powTwoCongruence]
    rintro ⟨z, hz⟩
    have diagonal_reads (w : ℚ ⊗[ℤ] first.equalizer second) :
        point first (tensorInclusion _ w) = point second (tensorInclusion _ w) := by
      induction w using TensorProduct.inductionOn with
      | tmul q a => exact congrArg (fun k : ℤ ↦ k • q) a.property
      | add x y hx hy => simp only [map_add, hx, hy]
    have h := diagonal_reads z
    change tensorInclusion _ z = _ at hz
    rw [hz] at h
    change (1 : ℤ) • (1 : ℚ) = (0 : ℤ) • (1 : ℚ) at h
    simp at h

end Subalgebra
