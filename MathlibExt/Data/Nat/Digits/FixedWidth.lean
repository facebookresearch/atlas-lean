/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Nat.Digits.Lemmas

/-! # Fixed-width digit reconstruction

The positional-value formula for `Nat.digits`, expressed as a finite sum over a prescribed width
using zero for any leading digit absent from the list.
-/

public section

namespace Nat

/-- **Reconstruction from zero-padded digits.** If `1 < b` and `n < b ^ w`, the weighted sum
of the first `w` base-`b` digits of `n`, in least-significant-first order and with missing
leading digits set to zero, is `n`. At width zero the sum is empty and the bound forces `n = 0`. -/
theorem sum_getD_digits_mul_pow {b n w : ℕ} (hb : 1 < b) (hn : n < b ^ w) :
    ∑ j : Fin w, (b.digits n).getD j 0 * b ^ (j : ℕ) = n := by
  let terms := (b.digits n).mapIdx fun j a ↦ a * b ^ j
  have hlen : terms.length ≤ w := by
    simpa [terms] using (digits_length_le_iff hb n).2 hn
  rw [← Finset.sum_range (fun j : ℕ ↦ (b.digits n).getD j 0 * b ^ j)]
  calc
    ∑ j ∈ Finset.range w, (b.digits n).getD j 0 * b ^ j =
        ∑ j ∈ Finset.range terms.length, (b.digits n).getD j 0 * b ^ j := by
      symm
      refine Finset.sum_subset (Finset.range_mono hlen) ?_
      intro j _ hj
      have hj' : (b.digits n).length ≤ j := by simpa [terms] using hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hj']
    _ = ∑ j : Fin terms.length, (b.digits n).getD j 0 * b ^ (j : ℕ) := Finset.sum_range _
    _ = ∑ j : Fin terms.length, terms[(j : ℕ)] := by
      apply Finset.sum_congr rfl
      intro j _
      have hj : (j : ℕ) < (b.digits n).length := by simpa [terms] using j.isLt
      simp [terms, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
    _ = terms.sum := by rw [← List.sum_ofFn, List.ofFn_getElem]
    _ = n := eq_mapIdx_digits_sum b n

end Nat
