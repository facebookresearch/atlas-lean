/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Transport.Accessibility
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Opportunity monotonicity and bounds

At fixed travel times and threshold, pointwise larger nonnegative
opportunities give no smaller threshold accessibility, and the
accessibility lies between zero and the total destination
opportunities over the same destination set.

## Main results

- `TransportAccessibility.thresholdOpportunitySum_mono_opportunities`:
  monotonicity in the opportunities.
- `TransportAccessibility.thresholdOpportunitySum_le_total`:
  accessibility is at most the total opportunities.
- `TransportAccessibility.thresholdOpportunitySum_nonneg`:
  accessibility is nonnegative.
-/

@[expose] public section

namespace TransportAccessibility

/-- Accessibility is monotone in the opportunities at fixed
travel times and threshold. -/
lemma thresholdOpportunitySum_mono_opportunities {ι : Type*}
    (s : Finset ι) (o₁ o₂ : ι → ℝ) (t : ι → Option NNReal)
    (T : NNReal) (ho : ∀ i ∈ s, o₁ i ≤ o₂ i) :
    thresholdOpportunitySum s o₁ t T
      ≤ thresholdOpportunitySum s o₂ t T := by
  rw [thresholdOpportunitySum_eq_filter_sum, thresholdOpportunitySum_eq_filter_sum]
  exact Finset.sum_le_sum fun i hi => ho i (Finset.mem_of_mem_filter i hi)

/-- Accessibility is bounded by the total opportunities when the opportunities are nonnegative. -/
lemma thresholdOpportunitySum_le_total {ι : Type*} (s : Finset ι)
    (o : ι → ℝ) (t : ι → Option NNReal) (T : NNReal)
    (ho : ∀ i ∈ s, 0 ≤ o i) :
    thresholdOpportunitySum s o t T ≤ ∑ i ∈ s, o i := by
  rw [thresholdOpportunitySum_eq_filter_sum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ s)
    fun i hi _ => ho i hi

/-- Accessibility is nonnegative for nonnegative opportunities. -/
lemma thresholdOpportunitySum_nonneg {ι : Type*} (s : Finset ι)
    (o : ι → ℝ) (t : ι → Option NNReal) (T : NNReal)
    (ho : ∀ i ∈ s, 0 ≤ o i) :
    0 ≤ thresholdOpportunitySum s o t T := by
  rw [thresholdOpportunitySum_eq_filter_sum]
  exact Finset.sum_nonneg fun i hi => ho i (Finset.mem_of_mem_filter i hi)

end TransportAccessibility
