/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.PointSetDensity

/-!
# Tests for the density of a finite planar point set

* The wanted predicate is `IsAlphaDense α` on sets of at least two points, by `rfl`.
* A set of two distinct points has spread `1`, so it is `α`-dense exactly when `1 ≤ α √2`. It is
  `α`-dense for every `α` that the wanted definition allows, and not `0`-dense.
* A single point has spread `0`, so it is `0`-dense.
-/

namespace MathlibExt.Geometry.PointSetDensityWanted

-- The wanted predicate is the general one on sets of at least two points.
example (α : ℝ) (hα : Real.sqrt 2 * Real.sqrt (Real.sqrt 3) / Real.sqrt Real.pi ≤ α)
    (P : { P : Finset (EuclideanSpace ℝ (Fin 2)) // 2 ≤ P.card }) :
    (alphaDense α hα).1 P = IsAlphaDense α P.val :=
  rfl

-- Two distinct points have spread `1`.
private theorem spread_pair {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    spread {a, b} = 1 := by
  have hd : dist a b ≠ 0 := dist_ne_zero.2 hab
  simp only [spread, Finset.coe_insert, Finset.coe_singleton, Metric.diam_pair,
    Set.infsep_pair]
  exact div_self hd

-- Two distinct points are `α`-dense exactly when `1 ≤ α √2`.
private theorem isAlphaDense_pair_iff (α : ℝ) {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    IsAlphaDense α {a, b} ↔ 1 ≤ α * Real.sqrt 2 := by
  rw [IsAlphaDense, spread_pair hab, Finset.card_pair hab]
  norm_num

-- Two distinct points are `α`-dense for every `α` that the wanted definition allows.
example (α : ℝ) (hα : Real.sqrt 2 * Real.sqrt (Real.sqrt 3) / Real.sqrt Real.pi ≤ α)
    {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) :
    (alphaDense α hα).1 ⟨{a, b}, (Finset.card_pair hab).ge⟩ := by
  change IsAlphaDense α {a, b}
  rw [isAlphaDense_pair_iff α hab]
  -- `α √2 ≥ 2 · 3^{1/4} / √π ≥ 1`, since `π ≤ 4 ≤ 4 √3`.
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h3 : 1 ≤ Real.sqrt 3 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by norm_num)
  have h33 : 1 ≤ Real.sqrt (Real.sqrt 3) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt h3
  have hs : Real.sqrt Real.pi ≤ 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt Real.pi_le_four
  have hc : 1 ≤ Real.sqrt 2 * Real.sqrt (Real.sqrt 3) / Real.sqrt Real.pi * Real.sqrt 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hpi, mul_right_comm, h2]
    nlinarith
  have hsq : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  nlinarith [mul_le_mul_of_nonneg_right hα hsq]

-- Outside the wanted definition's range of `α`: two distinct points are not `0`-dense.
example {a b : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) : ¬ IsAlphaDense 0 {a, b} := by
  rw [isAlphaDense_pair_iff 0 hab]
  norm_num

-- A single point has spread `0`, so it is `0`-dense.
example (a : EuclideanSpace ℝ (Fin 2)) : IsAlphaDense 0 {a} := by
  simp [IsAlphaDense, spread]

end MathlibExt.Geometry.PointSetDensityWanted
