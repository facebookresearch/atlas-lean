/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SetFamily.KahnKalai.Basic

/-!
# The `p`-biased product measure as finite sums

Identities for the weights `KahnKalai.bweight p W = p ^ |W| * (1 - p) ^ |X \ W|` on the subsets
of a finite type: they sum to `1`, the union of independent `a`- and `b`-biased subsets is
`(1 - (1 - a) (1 - b))`-biased, and the probability of containing a member of a family is
monotone in `p`.
-/

@[expose] public section

namespace KahnKalai

open Finset

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The `p`-biased weights are nonnegative for `p ∈ [0, 1]`. -/
theorem bweight_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (W : Finset X) :
    0 ≤ bweight p W := by
  sorry

/-- The `p`-biased weights of all subsets sum to `1`. -/
theorem sum_bweight (p : ℝ) : ∑ W : Finset X, bweight p W = 1 := by
  sorry

/-- **Unions of independent biased subsets.** The union of independent `a`- and `b`-biased
random subsets is `(1 - (1 - a)(1 - b))`-biased:
$\sum_W w_{1-(1-a)(1-b)}(W) f(W) = \sum_A \sum_B w_a(A) w_b(B) f(A \cup B)$. -/
theorem sum_bweight_union (a b : ℝ) (f : Finset X → ℝ) :
    ∑ W, bweight (1 - (1 - a) * (1 - b)) W * f W =
      ∑ A, ∑ B, bweight a A * bweight b B * f (A ∪ B) := by
  sorry

/-- `upProb` as a weighted sum of an indicator. -/
theorem upProb_eq_sum (p : ℝ) (H : Finset (Finset X)) :
    upProb p H = ∑ W, bweight p W * (if ∃ S ∈ H, S ⊆ W then 1 else 0) := by
  sorry

/-- `upProb` is nonnegative for `p ∈ [0, 1]`. -/
theorem upProb_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : Finset (Finset X)) :
    0 ≤ upProb p H := by
  sorry

/-- `upProb` is at most `1` for `p ∈ [0, 1]`. -/
theorem upProb_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : Finset (Finset X)) :
    upProb p H ≤ 1 := by
  sorry

/-- At `p = 0` the random subset is empty. -/
theorem upProb_zero (H : Finset (Finset X)) :
    upProb 0 H = if (∅ : Finset X) ∈ H then 1 else 0 := by
  sorry

/-- **Monotonicity in `p`.** For `0 ≤ p ≤ p' ≤ 1`, `upProb p H ≤ upProb p' H`. -/
theorem upProb_mono {p p' : ℝ} (hp0 : 0 ≤ p) (hpp' : p ≤ p') (hp'1 : p' ≤ 1)
    (H : Finset (Finset X)) : upProb p H ≤ upProb p' H := by
  sorry

end KahnKalai
