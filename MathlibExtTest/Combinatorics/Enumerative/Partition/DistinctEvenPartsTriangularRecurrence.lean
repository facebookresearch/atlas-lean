/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.Combinatorics.Enumerative.Partition.OverpartitionCongruence

namespace MetaMathlibExt

private def signedTriangularSum (n : ℕ) : ℤ :=
  ∑ j ∈ (Finset.range (n + 1)).filter (fun j => j * (j + 1) / 2 ≤ n),
    (-1 : ℤ) ^ ((j + 1) / 2) * (distinctEvenPartsCount (n - j * (j + 1) / 2) : ℤ)

-- Specialize the recurrence successively, starting from the actual empty-partition count.
example : distinctEvenPartsCount 6 = 9 := by
  have h₀ : distinctEvenPartsCount 0 = 1 := by decide
  have h₁ : signedTriangularSum 1 = 0 :=
    (distinctEvenParts_triangular_recurrence (n := 1)).trans (by decide)
  have h₂ : signedTriangularSum 2 = 1 :=
    (distinctEvenParts_triangular_recurrence (n := 2)).trans (by decide)
  have h₃ : signedTriangularSum 3 = 0 :=
    (distinctEvenParts_triangular_recurrence (n := 3)).trans (by decide)
  have h₄ : signedTriangularSum 4 = 0 :=
    (distinctEvenParts_triangular_recurrence (n := 4)).trans (by decide)
  have h₅ : signedTriangularSum 5 = 0 :=
    (distinctEvenParts_triangular_recurrence (n := 5)).trans (by decide)
  have h₆ : signedTriangularSum 6 = 1 :=
    (distinctEvenParts_triangular_recurrence (n := 6)).trans (by decide)
  norm_num [signedTriangularSum, Finset.sum_filter, Finset.sum_range_succ] at h₁ h₂ h₃ h₄ h₅ h₆
  omega

-- Degrees six and twelve are doubled triangular degrees; degree three is not.
example : signedTriangularSum 6 = 1 :=
  (distinctEvenParts_triangular_recurrence (n := 6)).trans (by decide)

example : signedTriangularSum 3 = 0 :=
  (distinctEvenParts_triangular_recurrence (n := 3)).trans (by decide)

example : signedTriangularSum 12 = 1 :=
  (distinctEvenParts_triangular_recurrence (n := 12)).trans (by decide)

end MetaMathlibExt
