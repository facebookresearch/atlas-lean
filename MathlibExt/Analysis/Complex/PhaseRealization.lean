/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Basic

/-!
# Diagonal phase factorization of complex arrays with real 4-cycles

Let `V : m → n → ℂ` be an array all of whose "4-cycle" products
`V i a * conj (V j a) * V j b * conj (V i b)` are real. If some column `c` and some row `r` have no
zero entries, then there are unit complex numbers `x i` and `y a` such that every
`x i * V i a * y a` is real: `V` is a real array up to diagonal phase changes on both sides. The
phases are `x i = conj (V i c) / |V i c|` and `y a = V r c * conj (V r a) / (|V r c| |V r a|)`.

## Main results

* `Complex.exists_unit_phases_im_mul_eq_zero`
-/

@[expose] public section

namespace Complex

/-- If all 4-cycle products of `V` are real and `V` has a nowhere-zero row and column, then
there are unit phases `x`, `y` with `(x i * V i a * y a).im = 0` for all `i`, `a`. -/
theorem exists_unit_phases_im_mul_eq_zero
    {m n : Type*}
    (V : m → n → ℂ)
    (hJ : ∀ i j a b, (V i a * star (V j a) * V j b * star (V i b)).im = 0)
    (hcross : ∃ r c, (∀ i, V i c ≠ 0) ∧ ∀ a, V r a ≠ 0) :
    ∃ x : m → ℂ, ∃ y : n → ℂ,
      (∀ i, ‖x i‖ = 1) ∧ (∀ a, ‖y a‖ = 1) ∧
        ∀ i a, (x i * V i a * y a).im = 0 := by
  rcases hcross with ⟨r, c, hc, hr⟩
  let x : m → ℂ := fun i => star (V i c) / ‖V i c‖
  let y : n → ℂ := fun a => (V r c * star (V r a)) / (‖V r c‖ * ‖V r a‖)
  refine ⟨x, y, ?_, ?_, ?_⟩
  · intro i
    simp [x, norm_ne_zero_iff.mpr (hc i)]
  · intro a
    simp [y, norm_ne_zero_iff.mpr (hc r),
      norm_ne_zero_iff.mpr (hr a)]
  · intro i a
    have hnum : (star (V i c) * V i a * (V r c * star (V r a))).im = 0 := by
      rw [show star (V i c) * V i a * (V r c * star (V r a)) =
          V r c * star (V i c) * V i a * star (V r a) by ring]
      exact hJ r i c a
    rw [show x i * V i a * y a =
        (star (V i c) * V i a * (V r c * star (V r a))) /
          ((‖V i c‖ : ℂ) * ((‖V r c‖ : ℂ) * (‖V r a‖ : ℂ))) by
      simp only [x, y]
      ring]
    rw [Complex.div_im]
    have hdenim :
        (((‖V i c‖ : ℂ) * ((‖V r c‖ : ℂ) * (‖V r a‖ : ℂ))).im) = 0 := by
      simp
    rw [hnum, hdenim]
    ring

end Complex
