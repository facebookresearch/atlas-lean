/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Star.Real

/-!
# The minimum-norm solution of an underdetermined linear system

For a real matrix `B` with `B * Bᵀ` invertible and a vector `w`, the vector
`x = Bᵀ (B Bᵀ)⁻¹ w` solves `B x = w`, has the least squared norm `x ⬝ᵥ x` among all solutions,
and `x ⬝ᵥ x = w ⬝ᵥ (B Bᵀ)⁻¹ w`.

Every other solution differs from `x` by a vector in the kernel of `B`, which is orthogonal to
`x` because `x` lies in the range of `Bᵀ`.

## Main results

* `Matrix.mulVec_transpose_inv_mulVec_min_norm`: solution, minimality and the norm formula.
-/

@[expose] public section

open Matrix

namespace Matrix

/-- If `B * Bᵀ` is invertible, `x = Bᵀ (B Bᵀ)⁻¹ w` solves `B x = w`, every solution `y` has
`x ⬝ᵥ x ≤ y ⬝ᵥ y`, and `x ⬝ᵥ x = w ⬝ᵥ (B Bᵀ)⁻¹ w`. -/
theorem mulVec_transpose_inv_mulVec_min_norm {n d : Type*} [Fintype n] [DecidableEq n]
    [Fintype d] (B : Matrix n d ℝ) (w : n → ℝ) (hG : IsUnit (B * B.transpose).det) :
    let x : d → ℝ := B.transpose *ᵥ ((B * B.transpose)⁻¹ *ᵥ w)
    B *ᵥ x = w ∧
      ∀ y : d → ℝ, B *ᵥ y = w → dotProduct x x ≤ dotProduct y y ∧
        dotProduct x x = dotProduct w ((B * B.transpose)⁻¹ *ᵥ w) := by
  dsimp
  let G : Matrix n n ℝ := B * B.transpose
  let z : n → ℝ := G⁻¹ *ᵥ w
  let x : d → ℝ := B.transpose *ᵥ z
  have hG' : IsUnit G.det := by simpa [G] using hG
  have hGinv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv _ hG'
  have hGz : G *ᵥ z = w := by
    change G *ᵥ (G⁻¹ *ᵥ w) = w
    rw [Matrix.mulVec_mulVec, hGinv, Matrix.one_mulVec]
  have hBx : B *ᵥ x = w := by
    change B *ᵥ (B.transpose *ᵥ z) = w
    rw [Matrix.mulVec_mulVec]
    exact hGz
  refine ⟨hBx, ?_⟩
  intro y hy
  let k : d → ℝ := y - x
  have hBk : B *ᵥ k = 0 := by
    simp only [k, Matrix.mulVec_sub, hy, hBx, sub_self]
  have hxk : dotProduct x k = 0 := by
    change dotProduct (B.transpose *ᵥ z) k = 0
    rw [Matrix.mulVec_transpose, dotProduct_comm]
    calc
      dotProduct k (z ᵥ* B) = dotProduct (z ᵥ* B) k := dotProduct_comm _ _
      _ = dotProduct z (B *ᵥ k) := (Matrix.dotProduct_mulVec z B k).symm
      _ = 0 := by rw [hBk, dotProduct_zero]
  have hnorm : dotProduct y y = dotProduct x x + dotProduct k k := by
    have hyx : y = x + k := by simp [k]
    rw [hyx]
    simp [dotProduct_add, hxk, dotProduct_comm k x]
  have hkk : 0 ≤ dotProduct k k := by
    simpa only [star_trivial] using dotProduct_self_star_nonneg k
  constructor
  · linarith
  · calc
      dotProduct x x = dotProduct (B.transpose *ᵥ z) x := rfl
      _ = dotProduct z (B *ᵥ x) := by
        rw [Matrix.mulVec_transpose, dotProduct_comm]
        calc
          dotProduct x (z ᵥ* B) = dotProduct (z ᵥ* B) x := dotProduct_comm _ _
          _ = dotProduct z (B *ᵥ x) := (Matrix.dotProduct_mulVec z B x).symm
      _ = dotProduct z w := by rw [hBx]
      _ = dotProduct w z := dotProduct_comm _ _
      _ = dotProduct w (G⁻¹ *ᵥ w) := rfl
      _ = dotProduct w ((B * B.transpose)⁻¹ *ᵥ w) := rfl

end Matrix
