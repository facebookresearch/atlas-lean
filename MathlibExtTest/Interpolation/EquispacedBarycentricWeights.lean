/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Interpolation.EquispacedBarycentricWeights
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

open Finset Lagrange

private noncomputable def raw (n : ℕ) (h : ℝ) (j : ℕ) :=
  nodalWeight (range (n + 1)) (fun i : ℕ => (i : ℝ) * h) j

-- The raw four-node product has the opposite global sign from the normalized vector.
example : raw 3 1 0 = -1 / 6 ∧ raw 3 1 1 = 1 / 2 ∧
    raw 3 1 2 = -1 / 2 ∧ raw 3 1 3 = 1 / 6 := by
  have w := ((equispaced_barycentric_weights (a := 0) (b := 3) (by norm_num)).1 3 (by decide)).1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> unfold raw
  · convert (w 0 (by decide)).1 using 1 <;> norm_num [Nat.factorial, Nat.choose]
  · convert (w 1 (by decide)).1 using 1 <;> norm_num [Nat.factorial, Nat.choose]
  · convert (w 2 (by decide)).1 using 1 <;> norm_num [Nat.factorial, Nat.choose]
  · convert (w 3 (by decide)).1 using 1 <;> norm_num [Nat.factorial, Nat.choose]

-- Doubling the spacing divides every four-node raw weight by eight, including its sign.
example (j : ℕ) (hj : j ≤ 3) : raw 3 2 j = raw 3 1 j / 8 := by
  have w₁ := (((equispaced_barycentric_weights (a := 0) (b := 3) (by norm_num)).1 3
    (by decide)).1 j hj).1
  have w₂ := (((equispaced_barycentric_weights (a := 0) (b := 6) (by norm_num)).1 3
    (by decide)).1 j hj).1
  norm_num [Nat.factorial] at w₁ w₂
  simpa [raw, w₁, w₂] using (by ring :
    (-1 : ℝ) ^ (3 - j) * ↑(Nat.choose 3 j) / 48 = (-1) ^ (3 - j) * ↑(Nat.choose 3 j) / 6 / 8)

private noncomputable def spread (n : ℕ) :=
  let s := range (n + 1)
  let hs : s.Nonempty := ⟨0, by simp [s]⟩
  s.sup' hs (fun j => |raw n 1 j|) / s.inf' hs (fun j => |raw n 1 j|)

-- A single subinterval, an even degree, and an odd degree with two central maxima.
example : spread 1 = 1 ∧ spread 4 = 6 ∧ spread 5 = 10 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [spread, raw] using
      ((equispaced_barycentric_weights (a := 0) (b := 1) (by norm_num)).1 1 (by decide)).2.2
  · simpa [spread, raw, Nat.choose] using
      ((equispaced_barycentric_weights (a := 0) (b := 4) (by norm_num)).1 4 (by decide)).2.2
  · simpa [spread, raw, Nat.choose] using
      ((equispaced_barycentric_weights (a := 0) (b := 5) (by norm_num)).1 5 (by decide)).2.2

-- Negative rescaling still interpolates nonconstant data, at a point strictly between the nodes.
example : (interpolate (range 2) (fun j : ℕ => (j : ℝ)) (fun j => 2 * j + 1)).eval (1 / 2) =
    2 := by
  have h := ((equispaced_barycentric_weights (a := 0) (b := 1) (by norm_num)).1 1
    (by decide)).2.1 (1 / 2) (by
      intro j hj
      have : j < 2 := mem_range.mp hj
      interval_cases j <;> norm_num) (fun j => 2 * j + 1) (-3) (by norm_num)
  norm_num [sum_range_succ, Nat.choose] at h ⊢
  exact h

-- With zero scale the quotient is zero, not the midpoint value 2 in the preceding test.
private theorem zero_scale_fails :
    (∑ j ∈ range 2, (0 : ℝ) * (-1) ^ j * ((1 / 2 : ℝ) - j)⁻¹ * (2 * j + 1)) /
      (∑ j ∈ range 2, (0 : ℝ) * (-1) ^ j * ((1 / 2 : ℝ) - j)⁻¹) ≠ 2 := by norm_num

-- At the left node the totalized quotient returns the right datum (3), not the left datum (1).
private theorem on_node_fails :
    (∑ j ∈ range 2, (-1 : ℝ) ^ j * ((0 : ℝ) - j)⁻¹ * (2 * j + 1)) /
      (∑ j ∈ range 2, (-1 : ℝ) ^ j * ((0 : ℝ) - j)⁻¹) ≠ 1 := by norm_num [sum_range_succ]

-- The product itself rejects the normalized sign as the raw sign, even at an endpoint.
private theorem raw_not_positive_at_zero : raw 3 1 0 ≠ 1 / 6 := by
  have he : (range (3 + 1)).erase 0 = {1, 2, 3} := by decide
  norm_num [raw, nodalWeight, he, prod_insert]
