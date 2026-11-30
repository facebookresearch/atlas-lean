/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Init

/-!
# Convolution-3SUM

This file defines the three-array Convolution-3SUM decision predicate on integer arrays of common
length `n`. The arrays are indexed from zero, and the sum of the first two indices must be less
than `n`, with no wraparound. The indices need not be distinct. Empty arrays have no solution.

## References

* Timothy M. Chan and Qizheng He, [Reducing 3SUM to Convolution-3SUM]
  (https://people.csail.mit.edu/virgi/6.s078/papers/sosa3sum.pdf), Symposium on Simplicity in
  Algorithms (SOSA), SIAM, 2020, pp. 1–7, Definition 2.2 (p. 2).
-/

public section

namespace Cslib.Algorithms.Lean.ThreeSum

/-- **Convolution-3SUM (three arrays).** For integer arrays `X`, `Y`, and `Z` of the same length
`n`, indexed by `0, …, n - 1`, there are indices `i` and `j` with `i + j < n` such that
`X[i] + Y[j] = Z[i + j]`. The index sum is taken in `Nat`, not modulo `n`; `i` and `j` may be
equal. The predicate is false for `n = 0`. This is Chan and He, Definition 2.2 (p. 2). -/
def ConvolutionThreeSum {n : Nat} (X Y Z : Fin n → Int) : Prop :=
  ∃ (i j : Fin n) (h : i.val + j.val < n), X i + Y j = Z ⟨i.val + j.val, h⟩

/-- **Exhaustive search for Convolution-3SUM.** For three integer arrays of common length `n`,
searching all ordered pairs of zero-based indices, rejecting pairs with `i + j ≥ n` and checking
`X[i] + Y[j] = Z[i + j]` for the rest, returns `true` exactly when the predicate holds. -/
theorem convolutionThreeSum_iff_any {n : Nat} (X Y Z : Fin n → Int) :
    ConvolutionThreeSum X Y Z ↔
      (List.finRange n).any (fun i => (List.finRange n).any fun j =>
        if h : i.val + j.val < n then decide (X i + Y j = Z ⟨i.val + j.val, h⟩) else false) =
        true := by
  simp only [List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, j, h, heq⟩
    exact ⟨i, j, by simp [h, heq]⟩
  · rintro ⟨i, j, hij⟩
    by_cases h : i.val + j.val < n
    · exact ⟨i, j, h, of_decide_eq_true (by simpa only [dite_eq_left h] using hij)⟩
    · simp only [dite_eq_right h, Bool.false_eq_true] at hij

end Cslib.Algorithms.Lean.ThreeSum
