/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.SummaryStatistic

/-!
# Summary-statistic checks

The summary action inverts an injective `f θ` on the actions in `A`, is `0` where no action
produces `y`, and the flow utility at `f θ a` is the original utility at `a`.
-/

@[expose] public section

namespace DomainsTest.Economics.SummaryStatistic

open Domains.Economics.SummaryStatistic

/-- For an injective `f θ`, the summary action at `f θ a` with `a ∈ A` is `a`. -/
theorem summaryAction_apply_of_injective (f : ℝ → ℝ → ℝ) (A : Set ℝ) (θ a : ℝ)
    (ha : a ∈ A) (hinj : Function.Injective (f θ)) : summaryAction f A θ (f θ a) = a := by
  have h : ∃ a' ∈ A, f θ a' = f θ a := ⟨a, ha, rfl⟩
  unfold summaryAction
  rw [dif_pos h]
  exact hinj (Classical.choose_spec h).2

/-- Where no action in `A` produces `y`, the summary action is `0`. -/
example (f : ℝ → ℝ → ℝ) (A : Set ℝ) (θ y : ℝ) (h : ¬ ∃ a ∈ A, f θ a = y) :
    summaryAction f A θ y = 0 := by
  unfold summaryAction
  rw [dif_neg h]

/-- For an injective `f θ` and `a ∈ A`, the flow utility at `f θ a` is `u θ a x`. -/
example (u : ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ) (A : Set ℝ) (θ a x : ℝ) (ha : a ∈ A)
    (hinj : Function.Injective (f θ)) : flowUtility u f A θ (f θ a) x = u θ a x := by
  rw [flowUtility, summaryAction_apply_of_injective f A θ a ha hinj]

end DomainsTest.Economics.SummaryStatistic
