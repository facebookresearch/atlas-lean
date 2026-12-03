/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Ramanujan.ReciprocalPi1103.BranchSelector

/-! # The multiplier of a local modular transformation

Differentiating the relation on period ratios identifies the multiplier algebraically on any real
analytic branch. The polynomial relation itself is not assumed to follow from pointwise data. -/

@[expose] public section

namespace MathlibExt.Analysis.Ramanujan.ReciprocalPi1103

namespace Ramanujan1103.Selector
open Set Filter Legendre14 Real
open scoped Topology
noncomputable section

/- Algebraic multiplier relation, derived from the equality of period ratios on a neighborhood. -/
theorem multiplier_square_of_period_relation {A B : ℝ → ℝ} {u p q : ℝ}
    (ha : A u ∈ Ioo 0 1) (hb : B u ∈ Ioo 0 1)
    (da : HasDerivAt A p u) (db : HasDerivAt B q u)
    (hperiod : (fun t => ratio (B t)) =ᶠ[𝓝 u] (fun t => ratio (A t) / 29)) :
    29 * q * (A u * (1 - A u)) * F (A u)^2 = p * (B u * (1 - B u)) * F (B u)^2 := by
  have h₁ := ((ratio_hasDerivAt hb).comp u db).congr_of_eventuallyEq hperiod.symm
  have h₂ := ((ratio_hasDerivAt ha).comp u da).div_const 29
  have h := h₁.unique h₂
  let c : ℝ := 1/(Real.sqrt 2 * Real.pi)
  let X := A u * (1-A u) * F (A u)^2
  let Y := B u * (1-B u) * F (B u)^2
  have a0 := ha.1
  have b0 := hb.1
  have a1 : 0 < 1-A u := by linarith [ha.2]
  have b1 : 0 < 1-B u := by linarith [hb.2]
  have f1 : 0 < F (A u) := by linarith [one_le_period ha]
  have f2 : 0 < F (B u) := by linarith [one_le_period hb]
  have X0 : X ≠ 0 := by dsimp [X]; positivity
  have Y0 : Y ≠ 0 := by dsimp [Y]; positivity
  have hc : c ≠ 0 := by dsimp [c]; positivity
  change -c / Y * q = -c / X * p / 29 at h
  field_simp at h
  dsimp [X,Y] at h
  linear_combination -h

end
end Ramanujan1103.Selector

end MathlibExt.Analysis.Ramanujan.ReciprocalPi1103
