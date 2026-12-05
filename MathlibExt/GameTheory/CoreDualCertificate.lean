/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.ApproximateCore
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Balanced dual certificates for the cost core

The primal maximizes total real shares under coalition cost ceilings. The dual minimizes
weighted cost over balanced nonnegative coalition weights. A strict dual improvement over the
grand-coalition cost is precisely a certificate that no allocation can recover the full cost.
The payoff coordinates need not be nonnegative. The empty coalition's weight is fixed at zero
without changing the objective, since its cost is zero.

Source: K. Jain and M. Mahdian, “Cost Sharing,” in *Algorithmic Game Theory*, Cambridge
University Press (2007), §15.2.1, Definition 15.3, Theorem 15.6 and programs (15.1)–(15.2).
-/

public section

namespace MathlibExt.GameTheory.ApproximateCore

open Finset ShapleyValue BondarevaShapleyWanted

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Against a balanced dual solution, no primal-feasible cost-sharing vector collects more
than the weighted coalition costs. Shares and costs may have either sign.

Source: Jain and Mahdian (2007), §15.2.1, weak duality for (15.1)–(15.2). -/
theorem IsBalancedWeights.total_le_weightedCost {w : Finset ι → ℝ} (hw : IsBalancedWeights w)
    (c : CoopGame ι) (x : ι → ℝ) (hx : ∀ S : Finset ι, (∑ i ∈ S, x i) ≤ c.charFun ↑S) :
    (∑ i, x i) ≤ ∑ S : Finset ι, w S * c.charFun ↑S := by
  calc
    (∑ i, x i) = ∑ i, (∑ S ∈ univ.filter (fun S : Finset ι => i ∈ S), w S) * x i := by
      simp only [hw.coverage, one_mul]
    _ = ∑ S : Finset ι, ∑ i : ι, if i ∈ S then w S * x i else 0 := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, Finset.sum_filter, ite_mul, zero_mul]
    _ = ∑ S : Finset ι, w S * (∑ i ∈ S, x i) := by
      apply sum_congr rfl
      intro S _
      rw [mul_sum, ← sum_filter]
      congr 1
      ext i
      simp
    _ ≤ _ := sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hx S) (hw.nonneg S)

/-- The cost-side Bondareva–Shapley theorem: a full-budget cost allocation exists precisely
when every balanced nonnegative family has weighted cost at least the grand-coalition cost.

Source: Jain and Mahdian (2007), Theorem 15.6. -/
theorem exists_costCore_iff (c : CoopGame ι) :
    (∃ x : ι → ℝ, IsGammaCore c 1 x) ↔
      ∀ w : Finset ι → ℝ, IsBalancedWeights w → c.charFun Set.univ ≤ ∑ S, w S * c.charFun ↑S := by
  constructor
  · rintro ⟨x, hx⟩ w hw
    have hb : c.charFun Set.univ ≤ ∑ i, x i := by simpa using hx.budgetBalance
    exact hb.trans (hw.total_le_weightedCost c x hx.noOvercharge)
  · intro h
    have hbal : IsBalanced (-c) := by
      apply (isBalanced_iff_forall_isBalancedWeights _).mpr
      intro w hw
      change (∑ S, w S * -c.charFun ↑S) ≤ -c.charFun Set.univ
      simpa only [mul_neg, sum_neg_distrib, neg_le_neg_iff] using
        (show -(∑ S, w S * c.charFun ↑S) ≤ -c.charFun Set.univ from neg_le_neg (h w hw))
    obtain ⟨z, hz⟩ := (bondareva_shapley (-c)).mpr hbal
    exact ⟨-z, (isGammaCore_one_iff_isCoreAllocation c (-z)).mpr (by simpa using hz)⟩

/-- An infeasible full-budget primal has a dual witness with *strictly* lower cost, and any
such witness rules out every full-budget allocation. Equality is not an infeasibility certificate.

Source: Jain and Mahdian (2007), Theorem 15.6, its proof and the example immediately after it. -/
theorem no_costCore_iff_exists_certificate (c : CoopGame ι) :
    (¬ ∃ x : ι → ℝ, IsGammaCore c 1 x) ↔
      ∃ w : Finset ι → ℝ, IsBalancedWeights w ∧ (∑ S, w S * c.charFun ↑S) < c.charFun Set.univ := by
  classical
  rw [exists_costCore_iff]
  push Not
  rfl

end MathlibExt.GameTheory.ApproximateCore
