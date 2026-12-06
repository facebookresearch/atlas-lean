/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Matrix.Mul

/-!
# The real part of the complex quadratic form of a real matrix

For a real square matrix `Y` and a complex vector `v = x + i y`, the real part of `v^* Y v`, with
`Y` viewed as a complex matrix, is `ᵗx Y x + ᵗy Y y`.

## Main results

* `Matrix.re_star_dotProduct_map_ofReal_mulVec`: the identity above.
-/

@[expose] public section

open Matrix

namespace Matrix

variable {n : Type*} [Fintype n]

/-- For a real square matrix `Y` and a complex vector `v = x + i y`, the real part of
`v^* Y v` is `ᵗx Y x + ᵗy Y y`. -/
theorem re_star_dotProduct_map_ofReal_mulVec (Y : Matrix n n ℝ) (v : n → ℂ) :
    (star v ⬝ᵥ Y.map ((↑) : ℝ → ℂ) *ᵥ v).re =
      (fun i ↦ (v i).re) ⬝ᵥ Y *ᵥ (fun i ↦ (v i).re) +
        (fun i ↦ (v i).im) ⬝ᵥ Y *ᵥ (fun i ↦ (v i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.star_apply, Matrix.map_apply, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

end Matrix
