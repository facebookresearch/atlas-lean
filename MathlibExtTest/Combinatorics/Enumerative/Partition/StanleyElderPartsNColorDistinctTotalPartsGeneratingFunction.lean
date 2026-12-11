/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.StanleyElderPartsNColorDistinctTotalPartsGeneratingFunction

/-!
# Tests for parts of distinct n-color partitions

The coefficient of degree four exercises both cardinality parities, including two parts of
the same size with different colors. We derive the two coefficient convolution formulas
from the generating-function theorem.

Source: Shruti Sharma and Amandeep Kaur, *Enumerating Parts of n-Color Partitions*,
INTEGERS 25 (2025), Article A94, Theorem 8 (`integers-2025-A94-thm-8`).
-/

open Finset MetaMathlibExt PowerSeries
open scoped PowerSeries.WithPiTopology

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.StanleyElderPartsNColorDistinctTotalPartsGeneratingFunction

private theorem small_parity_counts :
    ∀ n ∈ range 5,
      ((∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup ∧ Odd s.card), s.card),
        (∑ s ∈ (nColorPartitions n).filter (fun s => s.Nodup ∧ Even s.card), s.card)) =
          (n, if n < 3 then 0 else 4 * (n - 2)) := by
  decide +kernel

private noncomputable def unsignedInverse : ℚ⟦X⟧ :=
  (∏' m : ℕ, (1 + X ^ (m + 1)) ^ (m + 1))⁻¹

private noncomputable def signedInverse : ℚ⟦X⟧ :=
  (∏' m : ℕ, (1 - X ^ (m + 1)) ^ (m + 1))⁻¹

example :
    coeff 4 (∑' m : ℕ, ((m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (m + 1) *
      (1 + X ^ (m + 1))⁻¹) =
        coeff 3 unsignedInverse + 2 * coeff 2 unsignedInverse +
          7 * coeff 1 unsignedInverse + 12 * coeff 0 unsignedInverse := by
  rw [nColor_distinctTotalParts_generatingFunction.1, coeff_mul]
  have ha : antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide
  rw [ha]
  have hc := small_parity_counts
  simp only [Prod.mk.injEq] at hc
  norm_num [sum_insert, coeff_mk, -Nat.cast_sum,
    (hc 0 (by decide)).1, (hc 0 (by decide)).2,
    (hc 1 (by decide)).1, (hc 1 (by decide)).2,
    (hc 2 (by decide)).1, (hc 2 (by decide)).2,
    (hc 3 (by decide)).1, (hc 3 (by decide)).2,
    (hc 4 (by decide)).1, (hc 4 (by decide)).2, unsignedInverse]
  ring

example :
    coeff 4 (∑' m : ℕ, ((m + 1 : ℕ) : ℚ⟦X⟧) * X ^ (m + 1) *
      (1 - X ^ (m + 1))⁻¹) =
        coeff 3 signedInverse + 2 * coeff 2 signedInverse -
          coeff 1 signedInverse - 4 * coeff 0 signedInverse := by
  rw [nColor_distinctTotalParts_generatingFunction.2, coeff_mul]
  have ha : antidiagonal 4 = {(0, 4), (1, 3), (2, 2), (3, 1), (4, 0)} := by decide
  rw [ha]
  have hc := small_parity_counts
  simp only [Prod.mk.injEq] at hc
  norm_num [sum_insert, coeff_mk, -Nat.cast_sum,
    (hc 0 (by decide)).1, (hc 0 (by decide)).2,
    (hc 1 (by decide)).1, (hc 1 (by decide)).2,
    (hc 2 (by decide)).1, (hc 2 (by decide)).2,
    (hc 3 (by decide)).1, (hc 3 (by decide)).2,
    (hc 4 (by decide)).1, (hc 4 (by decide)).2, signedInverse]
  ring

end MathlibExtTest.Combinatorics.Enumerative.Partition.StanleyElderPartsNColorDistinctTotalPartsGeneratingFunction
