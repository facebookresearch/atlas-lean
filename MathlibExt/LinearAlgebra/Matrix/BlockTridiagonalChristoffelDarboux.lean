/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Algebra.Basic
import Mathlib.GroupTheory.GroupAction.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Christoffel–Darboux identity for block tridiagonal recurrences

Let `P k`, `Q k` be vector solutions of the block three-term recurrences
`x P k = A k P (k + 1) + B k P k + (A (k - 1))ᵀ P (k - 1)` and the same with `y`, `Q` (with no
`k - 1` term at `k = 0`), where every `B k` is symmetric. Then
`(x - y) ∑ k ≤ n, ⟪P k, Q k⟫ = ⟪A n P (n + 1), Q n⟫ - ⟪P n, A n Q (n + 1)⟫`: the summed
Wronskian telescopes. For scalar blocks this is the Christoffel–Darboux formula for orthogonal
polynomials.

## Main results

* `Matrix.sub_mul_sum_dotProduct_eq_of_blockTridiagonal`
-/

@[expose] public section

open Matrix Finset

namespace Matrix

/-- For solutions `P`, `Q` of the block tridiagonal recurrences with recurrence parameters `x`, `y`
and symmetric diagonal blocks, where the brackets `⬝ᵥ` are bilinear,
`(x - y) * ∑ k ∈ range (n + 1), P k ⬝ᵥ Q k` equals
`A n *ᵥ P (n + 1) ⬝ᵥ Q n - P n ⬝ᵥ A n *ᵥ Q (n + 1)`. -/
theorem sub_mul_sum_dotProduct_eq_of_blockTridiagonal {R : Type*} [CommRing R]
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (A : ∀ k, Matrix (ι k) (ι (k + 1)) R)
    (B : ∀ k, Matrix (ι k) (ι k) R)
    (P Q : ∀ k, ι k → R) (x y : R)
    (hBsymm : ∀ k, (B k)ᵀ = B k)
    (hP0 : x • P 0 = (A 0).mulVec (P 1) + (B 0).mulVec (P 0))
    (hP : ∀ k, x • P (k + 1) = (A (k + 1)).mulVec (P (k + 2)) +
      (B (k + 1)).mulVec (P (k + 1)) + ((A k)ᵀ).mulVec (P k))
    (hQ0 : y • Q 0 = (A 0).mulVec (Q 1) + (B 0).mulVec (Q 0))
    (hQ : ∀ k, y • Q (k + 1) = (A (k + 1)).mulVec (Q (k + 2)) +
      (B (k + 1)).mulVec (Q (k + 1)) + ((A k)ᵀ).mulVec (Q k))
    (n : ℕ) :
    (x - y) * ∑ k ∈ range (n + 1), dotProduct (P k) (Q k) =
      dotProduct ((A n).mulVec (P (n + 1))) (Q n) -
      dotProduct (P n) ((A n).mulVec (Q (n + 1))) := by
  -- Helper: ⟨Aᵀ (P k), Q (k+1)⟩ = ⟨P k, A (Q (k+1))⟩
  have adj : ∀ k, dotProduct (((A k)ᵀ).mulVec (P k)) (Q (k + 1)) =
      dotProduct (P k) ((A k).mulVec (Q (k + 1))) := by
    intro k
    calc dotProduct (((A k)ᵀ).mulVec (P k)) (Q (k + 1))
        = dotProduct (Q (k + 1)) (((A k)ᵀ).mulVec (P k)) := dotProduct_comm _ _
      _ = dotProduct (vecMul (Q (k + 1)) ((A k)ᵀ)) (P k) := dotProduct_mulVec _ _ _
      _ = dotProduct ((A k).mulVec (Q (k + 1))) (P k) := by rw [vecMul_transpose]
      _ = dotProduct (P k) ((A k).mulVec (Q (k + 1))) := dotProduct_comm _ _
  -- Helper: ⟨P (k+1), Aᵀ (Q k)⟩ = ⟨A (P (k+1)), Q k⟩
  have adj' : ∀ k, dotProduct (P (k + 1)) (((A k)ᵀ).mulVec (Q k)) =
      dotProduct ((A k).mulVec (P (k + 1))) (Q k) := by
    intro k
    calc dotProduct (P (k + 1)) (((A k)ᵀ).mulVec (Q k))
        = dotProduct (vecMul (P (k + 1)) ((A k)ᵀ)) (Q k) := dotProduct_mulVec _ _ _
      _ = dotProduct ((A k).mulVec (P (k + 1))) (Q k) := by rw [vecMul_transpose]
  -- Helper: B symmetric → ⟨B (P k), Q k⟩ = ⟨P k, B (Q k)⟩
  have Bsymm : ∀ k, dotProduct ((B k).mulVec (P k)) (Q k) =
      dotProduct (P k) ((B k).mulVec (Q k)) := by
    intro k
    have h : dotProduct (P k) (((B k)ᵀ).mulVec (Q k)) =
        dotProduct ((B k).mulVec (P k)) (Q k) := by
      calc dotProduct (P k) (((B k)ᵀ).mulVec (Q k))
          = dotProduct (vecMul (P k) ((B k)ᵀ)) (Q k) := dotProduct_mulVec _ _ _
        _ = dotProduct ((B k).mulVec (P k)) (Q k) := by rw [vecMul_transpose]
    rw [hBsymm k] at h
    exact h.symm
  induction n with
  | zero =>
    simp only [sum_range_succ, sum_range_zero, zero_add]
    have lhs : (x - y) * dotProduct (P 0) (Q 0) =
        dotProduct (x • P 0) (Q 0) - dotProduct (P 0) (y • Q 0) := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [lhs, hP0, hQ0]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination Bsymm 0
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    have expand : (x - y) * dotProduct (P (n + 1)) (Q (n + 1)) =
        dotProduct (x • P (n + 1)) (Q (n + 1)) - dotProduct (P (n + 1)) (y • Q (n + 1)) := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [expand, hP n, hQ n]
    simp only [add_dotProduct, dotProduct_add]
    linear_combination Bsymm (n + 1) + adj n - adj' n

end Matrix
