/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.MetricSpace.SemiMetric
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Powers of the Euclidean distance as semi-metrics

For `α > 0`, the function `ℓ(x, y) = ‖x - y‖ ^ α` on a real normed vector space is a semi-metric.
It satisfies the triangle inequality when `α ≤ 1`, by the subadditivity of `t ↦ t ^ α` on
`[0, ∞)`, and fails it when `α > 1` as soon as the space has a nonzero vector `v`: the points
`0`, `v`, `2 v` give `‖v‖ ^ α + ‖v‖ ^ α < (2 ‖v‖) ^ α`. On `ℝ^D` with the Euclidean norm and
`D ≥ 1` this is the remark after Assumption 1 in the references.

## Main definitions

* `SemiMetric.normSubRpow α hα`: the semi-metric `(x, y) ↦ ‖x - y‖ ^ α` on a normed additive
  commutative group, for `α > 0`.

## Main statements

* `SemiMetric.norm_sub_rpow`: on a real normed vector space and for `α > 0`, the function
  `(x, y) ↦ ‖x - y‖ ^ α` is a semi-metric; for `α ≤ 1` it satisfies the triangle inequality; for
  `α > 1` and a space with a nonzero vector it fails the triangle inequality at some points.

## References

* R. Munos, *Optimistic optimization of a deterministic function without the knowledge of its
  smoothness*, Advances in Neural Information Processing Systems 24 (NeurIPS 2011), Section 2,
  remark after Assumption 1.
* R. Munos, *From Bandits to Monte-Carlo Tree Search: The Optimistic Principle Applied to
  Optimization and Planning*, Foundations and Trends in Machine Learning 7(1), 2014, 1–129,
  Section 3.2.2, remark after Assumption 1.
-/

@[expose] public section

namespace SemiMetric

variable {E : Type*}

/- The semi-metric `(x, y) ↦ ‖x - y‖ ^ α` on a normed additive commutative group, for `α > 0`. -/
noncomputable def normSubRpow [NormedAddCommGroup E] (α : ℝ) (hα : 0 < α) : SemiMetric E where
  toFun x y := ‖x - y‖ ^ α
  nonneg' _ _ := Real.rpow_nonneg (norm_nonneg _) _
  symm' x y := by rw [norm_sub_rev]
  eq_zero_iff' x y := by rw [Real.rpow_eq_zero (norm_nonneg _) hα.ne', norm_sub_eq_zero_iff]

theorem coe_normSubRpow [NormedAddCommGroup E] (α : ℝ) (hα : 0 < α) :
    ⇑(normSubRpow (E := E) α hα) = fun x y ↦ ‖x - y‖ ^ α := rfl

/- For `0 ≤ α ≤ 1`, `‖x - y‖ ^ α` satisfies the triangle inequality in a seminormed additive
commutative group, by the subadditivity of `t ↦ t ^ α` on `[0, ∞)`. -/
theorem rpow_norm_sub_le_add [SeminormedAddCommGroup E] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (x y z : E) : ‖x - z‖ ^ α ≤ ‖x - y‖ ^ α + ‖y - z‖ ^ α :=
  (Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub x y z) hα0).trans
    (Real.rpow_add_le_add_rpow (norm_nonneg _) (norm_nonneg _) hα0 hα1)

/- For `α > 1` and a nonzero vector `v` of a real normed vector space, the points `0`, `v`, `2 v`
violate the triangle inequality for `‖x - y‖ ^ α`. -/
theorem rpow_norm_sub_triangle_counterexample [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ}
    (hα : 1 < α) {v : E} (hv : v ≠ 0) :
    ‖(0 : E) - v‖ ^ α + ‖v - (2 : ℝ) • v‖ ^ α < ‖(0 : E) - (2 : ℝ) • v‖ ^ α := by
  have h1 : ‖(0 : E) - v‖ = ‖v‖ := by rw [zero_sub, norm_neg]
  have h2 : ‖v - (2 : ℝ) • v‖ = ‖v‖ := by
    rw [two_smul, sub_add_cancel_left, norm_neg]
  have h3 : ‖(0 : E) - (2 : ℝ) • v‖ = 2 * ‖v‖ := by
    rw [zero_sub, norm_neg, norm_smul, Real.norm_two]
  have hc : 0 < ‖v‖ ^ α := Real.rpow_pos_of_pos (norm_pos_iff.2 hv) _
  have h2α : (2 : ℝ) < 2 ^ α := by
    simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hα
  rw [h1, h2, h3, Real.mul_rpow (by norm_num) (norm_nonneg _)]
  nlinarith

/-- **Powers of the Euclidean distance.** Let `E` be a real normed vector space and `α > 0`, and
let `ℓ(x, y) = ‖x - y‖ ^ α`. Then:
* `ℓ` is a semi-metric on `E`: some `SemiMetric E` is the function `(x, y) ↦ ‖x - y‖ ^ α`;
* if `α ≤ 1`, `ℓ` satisfies the triangle inequality, `ℓ(x, z) ≤ ℓ(x, y) + ℓ(y, z)` for all
  `x, y, z`, so it is a metric;
* if `α > 1` and `E` has a nonzero vector, `ℓ` fails the triangle inequality:
  `ℓ(x, z) > ℓ(x, y) + ℓ(y, z)` for some `x, y, z`.

The Euclidean space `ℝ^D` (`EuclideanSpace ℝ (Fin D)`) is such a space, with a nonzero vector
when `D ≥ 1`. The first two parts hold in every normed additive commutative group (`normSubRpow`,
`rpow_norm_sub_le_add`); the third uses `‖2 • v‖ = 2 ‖v‖`, which holds in a real normed vector
space. -/
theorem norm_sub_rpow [NormedAddCommGroup E] [NormedSpace ℝ E] {α : ℝ} (hα : 0 < α) :
    (∃ ℓ : SemiMetric E, ⇑ℓ = fun x y ↦ ‖x - y‖ ^ α) ∧
    (α ≤ 1 → ∀ x y z : E, ‖x - z‖ ^ α ≤ ‖x - y‖ ^ α + ‖y - z‖ ^ α) ∧
    (1 < α → Nontrivial E → ∃ x y z : E, ‖x - y‖ ^ α + ‖y - z‖ ^ α < ‖x - z‖ ^ α) :=
  ⟨⟨normSubRpow α hα, coe_normSubRpow α hα⟩, fun hα1 ↦ rpow_norm_sub_le_add hα.le hα1,
    fun hα1 _ ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : E)
      exact ⟨0, v, (2 : ℝ) • v, rpow_norm_sub_triangle_counterexample hα1 hv⟩⟩

end SemiMetric
