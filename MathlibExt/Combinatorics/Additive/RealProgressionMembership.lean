/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.IrrationalStepProgressions

/-!
# Membership in finite real progressions and integer intervals

Membership is equivalent to having an index in the appropriate range.
-/

namespace MetaMathlibExt

/-- **Membership in an initial integer interval.** A real number belongs to $I_n$ exactly when
it is the cast of a natural number less than $n$. -/
public theorem mem_realIntervalSet_iff {n : ℕ} {y : ℝ} :
    y ∈ realIntervalSet n ↔ ∃ i : ℕ, i < n ∧ (i : ℝ) = y := by
  simp only [realIntervalSet, Finset.mem_image, Finset.mem_range]

/-- **Membership in a finite arithmetic progression.** A real number belongs to $J(x, m, d)$
exactly when it equals $x + id$ for some natural number $i \le m$. -/
public theorem mem_realAPSet_iff {x y d : ℝ} {m : ℕ} :
    y ∈ realAPSet x m d ↔ ∃ i : ℕ, i ≤ m ∧ x + i * d = y := by
  simp only [realAPSet, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

end MetaMathlibExt
