/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Tails of geometric series

For `x` in a complete normed field with `‖x‖ < 1` and a natural number `k`, the tail
`∑_{n ≥ k} x ^ n` of the geometric series is `x ^ k / (1 - x)`.

## Main results

* `hasSum_geometric_tail_of_norm_lt_one`: the series `n ↦ if k ≤ n then x ^ n else 0` has sum
  `x ^ k / (1 - x)`.
-/

@[expose] public section

/-- **Tail of a geometric series.** Let `x` be an element of a complete normed field with
`‖x‖ < 1`. For every natural number `k`, the series `∑ n, (if k ≤ n then x ^ n else 0)` has sum
`x ^ k / (1 - x)`.

Source: derived here, from the geometric series `∑ n, x ^ n = (1 - x)⁻¹`. -/
theorem hasSum_geometric_tail_of_norm_lt_one {K : Type*} [NormedField K] [CompleteSpace K]
    {x : K} (h : ‖x‖ < 1) (k : ℕ) :
    HasSum (fun n : ℕ => if k ≤ n then x ^ n else 0) (x ^ k / (1 - x)) := by
  refine (hasSum_nat_add_iff' k).1 ?_
  have hs : ∑ i ∈ Finset.range k, (if k ≤ i then x ^ i else 0) = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [Finset.mem_range] at hi
      simp [show ¬ k ≤ i by omega]
  rw [hs, sub_zero]
  have hf : (fun n => if k ≤ n + k then x ^ (n + k) else 0) = fun n => x ^ k * x ^ n := by
    funext n
    simp only [show k ≤ n + k by omega, ↓reduceIte]
    rw [pow_add, mul_comm]
  rw [hf, div_eq_mul_inv]
  exact (hasSum_geometric_of_norm_lt_one h).mul_left (x ^ k)
