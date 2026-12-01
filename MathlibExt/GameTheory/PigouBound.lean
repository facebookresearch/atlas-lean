/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.ENNReal.Inv
public import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Ring

/-!
# The Pigou bound of a class of latency functions

In a two-link network carrying demand `r`, one link has latency `c` and the other has
constant latency `c r`. Routing all the demand on the first link gives the equilibrium cost
`r * c r`. Sending `x` units on it instead gives split cost `x * c x + (r - x) * c r`.
For `x > r` this is an algebraic comparison, not a feasible flow; monotonicity implies its
cost is at least the equilibrium cost. Thus enlarging the split domain to all nonnegative
`x` does not change the supremum of the cost ratios. We count a zero-cost comparison as `1`.
This file defines the bound and does not assert a price-of-anarchy theorem for general networks.

## References

* T. Roughgarden, *CS364A: Algorithmic Game Theory*, Stanford University, 2013,
  Lecture 11, §3, equations (1)–(2).
-/

@[expose] public section

namespace MathlibExt.GameTheory.Pigou

open scoped NNReal ENNReal

/-- A nonnegative, continuous, nondecreasing latency function on nonnegative flows. -/
structure Latency where
  /-- The latency at a given flow. -/
  toFun : ℝ≥0 → ℝ≥0
  /-- Latency cannot fall as the flow increases. -/
  monotone : Monotone toFun
  /-- Latency varies continuously with the flow. -/
  continuous : Continuous toFun

/-- The total cost of routing the whole demand `r` on the variable-latency link. -/
def equilibriumCost (c : Latency) (r : ℝ≥0) : ℝ :=
  (r : ℝ) * (c.toFun r : ℝ)

/-- The cost of using flow `x` on the variable-latency link and `r - x` on the constant link.
The difference is taken in `ℝ`, so the formula also defines a comparison for `x > r`. -/
def splitCost (c : Latency) (r x : ℝ≥0) : ℝ :=
  (x : ℝ) * (c.toFun x : ℝ) + ((r : ℝ) - (x : ℝ)) * (c.toFun r : ℝ)

/-- At the split `x = r`, the cost is that of the all-on-one-link equilibrium. -/
theorem splitCost_self (c : Latency) (r : ℝ≥0) :
    splitCost c r r = equilibriumCost c r := by
  simp only [splitCost, equilibriumCost, sub_self, zero_mul, add_zero]

/-- An algebraic split with `r ≤ x` costs at least the all-on-one-link equilibrium. -/
theorem equilibriumCost_le_splitCost_of_le (c : Latency) {r x : ℝ≥0} (h : r ≤ x) :
    equilibriumCost c r ≤ splitCost c r x := by
  have hm : (c.toFun r : ℝ) ≤ (c.toFun x : ℝ) := c.monotone h
  calc
    equilibriumCost c r ≤ equilibriumCost c r + (x : ℝ) * ((c.toFun x : ℝ) - c.toFun r) :=
      le_add_of_nonneg_right (mul_nonneg x.property (sub_nonneg.mpr hm))
    _ = splitCost c r x := by
      unfold equilibriumCost splitCost
      ring

/-- The two-link split formula is nonnegative even when the split is outside `[0, r]`. -/
theorem splitCost_nonneg (c : Latency) (r x : ℝ≥0) : 0 ≤ splitCost c r x := by
  by_cases h : x ≤ r
  · exact add_nonneg (mul_nonneg x.property (c.toFun x).property)
      (mul_nonneg (sub_nonneg.mpr (show (x : ℝ) ≤ (r : ℝ) from h)) (c.toFun r).property)
  · exact (mul_nonneg r.property (c.toFun r).property).trans
      (equilibriumCost_le_splitCost_of_le c (le_of_not_ge h))

/-- A zero-cost split also has zero equilibrium cost in the two-link comparison. -/
theorem equilibriumCost_eq_zero_of_splitCost_eq_zero (c : Latency) {r x : ℝ≥0}
    (h : splitCost c r x = 0) : equilibriumCost c r = 0 := by
  by_cases hx : r ≤ x
  · have hle := equilibriumCost_le_splitCost_of_le c hx
    rw [h] at hle
    exact le_antisymm hle (mul_nonneg r.property (c.toFun r).property)
  · have hlt : (x : ℝ) < (r : ℝ) := lt_of_not_ge hx
    have hsum : (x : ℝ) * (c.toFun x : ℝ) +
        ((r : ℝ) - (x : ℝ)) * (c.toFun r : ℝ) = 0 := h
    have hle : ((r : ℝ) - (x : ℝ)) * (c.toFun r : ℝ) ≤ 0 :=
      (le_add_of_nonneg_left (mul_nonneg x.property (c.toFun x).property)).trans_eq hsum
    have hc : (c.toFun r : ℝ) ≤ 0 := nonpos_of_mul_nonpos_right hle (sub_pos.mpr hlt)
    simp only [equilibriumCost, le_antisymm hc (c.toFun r).property, mul_zero]

/-- The ratio of all-on-one-link equilibrium cost to two-link split cost. A comparison of
zero costs is assigned `1`, and the ratio takes values in the extended nonnegative reals. -/
noncomputable def ratio (c : Latency) (r x : ℝ≥0) : ℝ≥0∞ :=
  if splitCost c r x = 0 then 1 else ENNReal.ofReal (equilibriumCost c r / splitCost c r x)

/-- Comparing the equilibrium split to itself gives ratio `1`, including at zero demand. -/
theorem ratio_self (c : Latency) (r : ℝ≥0) : ratio c r r = 1 := by
  rw [ratio, splitCost_self]
  by_cases h : equilibriumCost c r = 0
  · exact ite_eq_left h
  · rw [ite_eq_right h, div_self h, ENNReal.ofReal_one]

/-- A split with `r ≤ x` cannot yield a ratio above `1`. -/
theorem ratio_le_one_of_le (c : Latency) {r x : ℝ≥0} (h : r ≤ x) : ratio c r x ≤ 1 := by
  by_cases hz : splitCost c r x = 0
  · rw [ratio, ite_eq_left hz]
  · rw [ratio, ite_eq_right hz, ← ENNReal.ofReal_one]
    have hp := lt_of_le_of_ne (splitCost_nonneg c r x) (fun h => hz h.symm)
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hp).mpr
      (by simpa only [one_mul] using equilibriumCost_le_splitCost_of_le c h))

/-- The Pigou bound is the supremum of two-link cost ratios over a family of latencies,
all nonnegative demands and all nonnegative splits. It is `0` for the empty family. -/
noncomputable def bound (C : Set Latency) : ℝ≥0∞ :=
  ⨆ (c : C) (r : ℝ≥0) (x : ℝ≥0), ratio c.val r x

/-- Each two-link ratio of a latency in the family is at most the Pigou bound. -/
theorem ratio_le_bound {C : Set Latency} (c : C) (r x : ℝ≥0) :
    ratio c.val r x ≤ bound C := by
  unfold bound
  exact le_iSup_of_le c (le_iSup_of_le r (le_iSup (fun y => ratio c.val r y) x))

/-- The supremum of two-link cost ratios over the family, demands and only feasible splits. -/
noncomputable def feasibleBound (C : Set Latency) : ℝ≥0∞ :=
  ⨆ (c : C) (r : ℝ≥0) (x : Set.Iic r), ratio c.val r x.val

private theorem ratio_le_feasibleBound {C : Set Latency} (c : C) (r : ℝ≥0)
    (x : Set.Iic r) : ratio c.val r x.val ≤ feasibleBound C := by
  unfold feasibleBound
  exact le_iSup_of_le c (le_iSup_of_le r (le_iSup (fun y : Set.Iic r => ratio c.val r y.val) x))

/-- Taking the supremum over all nonnegative splits gives the same Pigou bound as taking it
only over splits `0 ≤ x ≤ r`. A split beyond `r` is no better than `x = r`. -/
theorem bound_eq_feasibleBound (C : Set Latency) : bound C = feasibleBound C := by
  apply le_antisymm
  · unfold bound
    refine iSup_le fun c => iSup_le fun r => iSup_le fun x => ?_
    by_cases h : x ≤ r
    · exact ratio_le_feasibleBound c r ⟨x, h⟩
    · have hr : ratio c.val r r ≤ feasibleBound C := ratio_le_feasibleBound c r ⟨r, le_rfl⟩
      rw [ratio_self] at hr
      exact (ratio_le_one_of_le c.val (le_of_not_ge h)).trans hr
  · unfold feasibleBound
    exact iSup_le fun c => iSup_le fun r => iSup_le fun x => ratio_le_bound c r x.val

/-- A nonempty family has Pigou bound at least `1`, witnessed by the equilibrium split. -/
theorem one_le_bound {C : Set Latency} (hC : C.Nonempty) : 1 ≤ bound C := by
  obtain ⟨c, hc⟩ := hC
  have h := ratio_le_bound (⟨c, hc⟩ : C) 0 0
  rwa [ratio_self] at h

end MathlibExt.GameTheory.Pigou
