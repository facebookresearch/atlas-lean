/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Geometry.TwoD

/-!
# Triangle area after projective normalization

For homogeneous columns `u_j = (x_j, y_j, w_j)` with positive weights, the unsigned
area of the triangle with vertices `p_j = (x_j / w_j, y_j / w_j)` equals
`|det M| / (2 * w₁ * w₂ * w₃)`, where `M` has columns `u₁, u₂, u₃`. If every weight
is at most `K` and `0 ≤ τ ≤ |det M|`, the area is at least `τ / (2 * K^3)`.

## i. Overview

The unsigned area is the absolute value of `EuclideanGeometry.orientedTriangleArea`,
which `EuclideanGeometry.orientedTriangleArea_eq_det` writes as a `3 × 3` determinant
with last row `(1, 1, 1)`. Scaling each column (`Matrix.det_updateCol_smul`) shows
`det M` is the product of the weights times the normalized determinant; the lower
bound follows by cross-multiplication (`div_le_div_iff₀`) from `τ ≤ |det M|` and
`w₁ * w₂ * w₃ ≤ K^3`.

## ii. Key results

- `triangleAreaAfterProjectiveNormalization`: the area formula and the lower bound.

## iii. References

- Atlas, “Triangle area after projective normalization”, using
  [`orientedTriangleArea_eq_det`](https://github.com/facebookresearch/atlas-lean/blob/d87e011873a4372df7f55abb975e29a11306ac29/MathlibExt/Geometry/TwoD.lean#L201-L222)
  and Mathlib's
  [`Matrix.det_updateCol_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L429-L432).
-/

@[expose] public section

namespace MathlibExt.Geometry.TriangleAreaAfterProjectiveNormalization

open EuclideanGeometry
open scoped EuclideanGeometry EuclideanSpace

/-- The determinant of the homogeneous matrix `M` is the product of the weights
times the determinant of the normalized matrix with last row `(1, 1, 1)`. Each column
is scaled with `Matrix.det_updateCol_smul`, then the scaled matrix is identified with `M`. -/
private theorem det_homogeneous_eq_weights_mul_det_normalized
    (x1 y1 w1 x2 y2 w2 x3 y3 w3 : ℝ)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) :
    Matrix.det !![x1, x2, x3; y1, y2, y3; w1, w2, w3]
      = w1 * w2 * w3 * Matrix.det !![x1 / w1, x2 / w2, x3 / w3;
                                     y1 / w1, y2 / w2, y3 / w3;
                                     (1 : ℝ), 1, 1] := by
  have e1 : w1 ≠ 0 := ne_of_gt hw1
  have e2 : w2 ≠ 0 := ne_of_gt hw2
  have e3 : w3 ≠ 0 := ne_of_gt hw3
  set N : Matrix (Fin 3) (Fin 3) ℝ :=
    !![x1 / w1, x2 / w2, x3 / w3;
       y1 / w1, y2 / w2, y3 / w3;
       (1 : ℝ), 1, 1] with hN
  set c0 : Fin 3 → ℝ := fun i => N i 0 with hc0
  set M1 : Matrix (Fin 3) (Fin 3) ℝ := N.updateCol 0 (w1 • c0) with hM1
  set c1 : Fin 3 → ℝ := fun i => M1 i 1 with hc1
  set M2 : Matrix (Fin 3) (Fin 3) ℝ := M1.updateCol 1 (w2 • c1) with hM2
  set c2 : Fin 3 → ℝ := fun i => M2 i 2 with hc2
  set M3 : Matrix (Fin 3) (Fin 3) ℝ := M2.updateCol 2 (w3 • c2) with hM3
  have h1 : M1.det = w1 * N.det := by
    rw [hM1, hc0, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
  have h2 : M2.det = w2 * M1.det := by
    rw [hM2, hc1, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
  have h3 : M3.det = w3 * M2.det := by
    rw [hM3, hc2, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]
  have hM3 : M3 = !![x1, x2, x3; y1, y2, y3; w1, w2, w3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hM3, hM2, hM1, hc2, hc1, hc0, hN,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, smul_eq_mul,
        mul_div_cancel₀ _ e1, mul_div_cancel₀ _ e2, mul_div_cancel₀ _ e3,
        Matrix.vecHead, Pi.smul_apply, mul_one]
  rw [← hM3, h3, h2, h1]
  ring

/-- The unsigned area of the normalized triangle `p_j = (x_j / w_j, y_j / w_j)` is
`|det M| / (2 * w₁ * w₂ * w₃)`. The area formula with last row `(1, 1, 1)` and the
determinant scaling above give this after taking absolute values. -/
private theorem abs_orientedTriangleArea_eq
    (x1 y1 w1 x2 y2 w2 x3 y3 w3 : ℝ)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) :
    |orientedTriangleArea ((WithLp.toLp 2 ![x1 / w1, y1 / w1]) : ℝ²)
        ((WithLp.toLp 2 ![x2 / w2, y2 / w2]) : ℝ²)
        ((WithLp.toLp 2 ![x3 / w3, y3 / w3]) : ℝ²)|
      = |Matrix.det !![x1, x2, x3; y1, y2, y3; w1, w2, w3]| / (2 * w1 * w2 * w3) := by
  have e1 : w1 ≠ 0 := ne_of_gt hw1
  have e2 : w2 ≠ 0 := ne_of_gt hw2
  have e3 : w3 ≠ 0 := ne_of_gt hw3
  have hW : (0 : ℝ) < w1 * w2 * w3 := by positivity
  rw [orientedTriangleArea_eq_det]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [det_homogeneous_eq_weights_mul_det_normalized x1 y1 w1 x2 y2 w2 x3 y3 w3 hw1 hw2
    hw3, abs_mul, abs_of_pos hW, abs_div, abs_of_pos (show (0 : ℝ) < 2 by positivity)]
  field_simp

/-- Lower bound for the unsigned area: if every weight is at most `K` and
`τ ≤ |det M|`, then `τ / (2 * K^3)` is at most the area. After rewriting with
the area formula, cross-multiplication reduces this to
`τ ≤ |det M|` and `w₁ * w₂ * w₃ ≤ K^3`. -/
private theorem div_le_abs_orientedTriangleArea
    (x1 y1 w1 x2 y2 w2 x3 y3 w3 K τ : ℝ)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3)
    (hw1K : w1 ≤ K) (hw2K : w2 ≤ K) (hw3K : w3 ≤ K)
    (hτdet : τ ≤ |Matrix.det !![x1, x2, x3; y1, y2, y3; w1, w2, w3]|) :
    τ / (2 * K ^ 3) ≤ |orientedTriangleArea ((WithLp.toLp 2 ![x1 / w1, y1 / w1]) : ℝ²)
        ((WithLp.toLp 2 ![x2 / w2, y2 / w2]) : ℝ²)
        ((WithLp.toLp 2 ![x3 / w3, y3 / w3]) : ℝ²)| := by
  rw [abs_orientedTriangleArea_eq x1 y1 w1 x2 y2 w2 x3 y3 w3 hw1 hw2 hw3]
  have hK : 0 < K := lt_of_lt_of_le hw1 hw1K
  have hW : (0 : ℝ) < 2 * w1 * w2 * w3 := by positivity
  have hK3 : (0 : ℝ) < 2 * K ^ 3 := by positivity
  have hD : (0 : ℝ) ≤ |Matrix.det !![x1, x2, x3; y1, y2, y3; w1, w2, w3]| :=
    abs_nonneg _
  rw [div_le_div_iff₀ hK3 hW]
  have hK0 : (0 : ℝ) ≤ K := le_of_lt hK
  have h12 : w1 * w2 ≤ K * K := mul_le_mul hw1K hw2K (le_of_lt hw2) hK0
  have hKK : (0 : ℝ) ≤ K * K := by positivity
  have hWle : w1 * w2 * w3 ≤ K ^ 3 :=
    calc w1 * w2 * w3 ≤ K * K * K := mul_le_mul h12 hw3K (le_of_lt hw3) hKK
      _ = K ^ 3 := by ring
  have h2 : 2 * w1 * w2 * w3 ≤ 2 * K ^ 3 := by linarith
  calc τ * (2 * w1 * w2 * w3)
      ≤ |Matrix.det !![x1, x2, x3; y1, y2, y3; w1, w2, w3]| * (2 * w1 * w2 * w3) :=
        mul_le_mul_of_nonneg_right hτdet (le_of_lt hW)
    _ ≤ |Matrix.det !![x1, x2, x3; y1, y2, y3; w1, w2, w3]| * (2 * K ^ 3) :=
        mul_le_mul_of_nonneg_left h2 hD

set_option linter.unusedVariables false in
/-- **Triangle area after projective normalization.** For homogeneous columns
`u_j = (x_j, y_j, w_j)` with positive weights, let `p_j = (x_j / w_j, y_j / w_j)`.
The unsigned triangle area is `|det M| / (2 * w₁ * w₂ * w₃)`, where `M` has columns
`u₁, u₂, u₃`. If every weight is at most `K` and `0 ≤ τ ≤ |det M|`, the area is at
least `τ / (2 * K^3)`. These conditions imply `K > 0`; degenerate triangles are allowed.

Source: Atlas, “Triangle area after projective normalization”, using
[`orientedTriangleArea_eq_det`](https://github.com/facebookresearch/atlas-lean/blob/d87e011873a4372df7f55abb975e29a11306ac29/MathlibExt/Geometry/TwoD.lean#L201-L222)
and Mathlib's
[`Matrix.det_updateCol_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Determinant/Basic.lean#L429-L432).
-/
public theorem triangleAreaAfterProjectiveNormalization
    (x1 y1 w1 x2 y2 w2 x3 y3 w3 : ℝ)
    (hw1 : 0 < w1) (hw2 : 0 < w2) (hw3 : 0 < w3) :
    let p1 : ℝ² := WithLp.toLp 2 ![x1 / w1, y1 / w1]
    let p2 : ℝ² := WithLp.toLp 2 ![x2 / w2, y2 / w2]
    let p3 : ℝ² := WithLp.toLp 2 ![x3 / w3, y3 / w3]
    let M : Matrix (Fin 3) (Fin 3) ℝ := !![x1, x2, x3; y1, y2, y3; w1, w2, w3]
    let A : ℝ := |orientedTriangleArea p1 p2 p3|
    A = |M.det| / (2 * w1 * w2 * w3) ∧
      ∀ (K τ : ℝ) (hw1K : w1 ≤ K) (hw2K : w2 ≤ K) (hw3K : w3 ≤ K)
        (hτ0 : 0 ≤ τ) (hτdet : τ ≤ |M.det|), τ / (2 * K ^ 3) ≤ A
    := by
  exact ⟨abs_orientedTriangleArea_eq x1 y1 w1 x2 y2 w2 x3 y3 w3 hw1 hw2 hw3,
    fun K τ hw1K hw2K hw3K hτ0 hτdet =>
      div_le_abs_orientedTriangleArea x1 y1 w1 x2 y2 w2 x3 y3 w3 K τ
        hw1 hw2 hw3 hw1K hw2K hw3K hτdet⟩

end MathlibExt.Geometry.TriangleAreaAfterProjectiveNormalization
