/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.NormNum

/-! # The operator norm need not be an inner product norm -/

open Module InnerProductSpace
open scoped InnerProductSpace

namespace ContinuousLinearMap

/-- **The operator norm does not come from an inner product when both dimensions exceed one.**
Let $V$ and $W$ be finite-dimensional real or complex inner product spaces of dimension at least
two. There is no inner product on the space of linear maps from $V$ to $W$ that induces the
operator norm.

Source: posed as an exercise in S. Axler, *Linear Algebra Done Right*, 4th ed., Springer,
[§7F, Exercise 21, p. 295](https://linear.axler.net/LADR4e.pdf#page=309), under the real or
complex inner product space assumptions of [p. 227](https://linear.axler.net/LADR4e.pdf#page=241).
-/
public theorem not_innerProductSpace_opNorm {K E F : Type*} [RCLike K]
    [NormedAddCommGroup E] [InnerProductSpace K E] [FiniteDimensional K E]
    [NormedAddCommGroup F] [InnerProductSpace K F] [FiniteDimensional K F]
    (hE : 2 ≤ finrank K E) (hF : 2 ≤ finrank K F) :
    ¬ Nonempty (InnerProductSpace K (E →L[K] F)) := by
  let e := (stdOrthonormalBasis K E) ∘ Fin.castLE hE
  let f := (stdOrthonormalBasis K F) ∘ Fin.castLE hF
  have he : Orthonormal K e := (stdOrthonormalBasis K E).orthonormal.comp _ (Fin.castLE_injective _)
  have hf : Orthonormal K f := (stdOrthonormalBasis K F).orthonormal.comp _ (Fin.castLE_injective _)
  let A := rankOne K (f 0) (e 0)
  let B := rankOne K (f 1) (e 1)
  have hA : ‖A‖ = 1 := by simp [A, he.norm_eq_one, hf.norm_eq_one]
  have hB : ‖B‖ = 1 := by simp [B, he.norm_eq_one, hf.norm_eq_one]
  -- Orthogonality controls the output norm, and Bessel's inequality controls the inputs.
  have hsign (c : K) (hc : ‖c‖ = 1) : ‖A + c • B‖ = 1 := by
    apply le_antisymm
    · apply opNorm_le_bound _ zero_le_one; intro x; rw [one_mul]
      change ‖⟪e 0, x⟫_K • f 0 + c • (⟪e 1, x⟫_K • f 1)‖ ≤ ‖x‖
      apply le_of_sq_le_sq _ (norm_nonneg _)
      rw [norm_add_sq (𝕜 := K)]
      simp only [inner_smul_left, inner_smul_right, hf.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1),
        mul_zero, RCLike.zero_re, add_zero, norm_smul, hf.norm_eq_one, mul_one, hc, one_mul]
      simpa only [Fin.sum_univ_two] using he.sum_inner_products_le (s := Finset.univ) x
    · have h := (A + c • B).le_opNorm (e 0)
      simpa only [add_apply, _root_.smul_apply, A, B, rankOne_apply,
        inner_self_eq_one_of_norm_eq_one (he.norm_eq_one 0),
        he.inner_eq_zero (by decide : (1 : Fin 2) ≠ 0), one_smul, zero_smul, smul_zero,
        add_zero, he.norm_eq_one, hf.norm_eq_one, mul_one] using h
  have hadd : ‖A + B‖ = 1 := by simpa using hsign 1 (norm_one : ‖(1 : K)‖ = 1)
  have hsub : ‖A - B‖ = 1 := by simpa [sub_eq_add_neg] using hsign (-1) (by simp)
  rintro ⟨I⟩
  have h := @parallelogram_law_with_norm K _ _ _ I A B
  norm_num [hadd, hsub, hA, hB] at h

end ContinuousLinearMap
