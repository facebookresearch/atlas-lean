/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.StdSimplexWeights

/-! # Normalizing weights without assigning mass to an empty row -/

@[expose] public noncomputable section

namespace Convexity.StdSimplex

/-- For finite real weights `w`, return `w i / ∑ j, w j` at each coordinate. At nonzero
total mass this is `normalizeWeights`; at zero total mass return zero, not uniform weights. -/
def normalizeWeightsOrZero {α : Type*} [Fintype α] (w : α → ℝ) (i : α) : ℝ :=
  if ∑ j, w j = 0 then 0 else normalizeWeights w i

/-- The zero-preserving normalization of any finite real weights equals coordinatewise
`w i / ∑ j, w j`, with division by zero equal to zero. -/
theorem normalizeWeightsOrZero_eq_div {α : Type*} [Fintype α] (w : α → ℝ) (i : α) :
    normalizeWeightsOrZero w i = w i / ∑ j, w j := by
  by_cases h : ∑ j, w j = 0 <;> simp [normalizeWeightsOrZero, normalizeWeights, h]

/-- If all finite weights are nonnegative, so are their zero-preserving normalized weights. -/
theorem normalizeWeightsOrZero_nonneg {α : Type*} [Fintype α] {w : α → ℝ}
    (h : ∀ i, 0 ≤ w i) (i : α) : 0 ≤ normalizeWeightsOrZero w i := by
  unfold normalizeWeightsOrZero
  split <;> first | exact le_rfl | exact normalizeWeights_nonneg h i

/-- For finite real weights of nonzero total mass, their zero-preserving normalization
sums to one. Individual weights need not be nonnegative for this identity. -/
theorem sum_normalizeWeightsOrZero {α : Type*} [Fintype α] {w : α → ℝ} (h : ∑ i, w i ≠ 0) :
    ∑ i, normalizeWeightsOrZero w i = 1 := by
  simp only [normalizeWeightsOrZero_eq_div, ← Finset.sum_div, div_self h]

end Convexity.StdSimplex
