/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Online.ProcessWorkingSet

public section

namespace Cslib.Algorithms.Lean.Online.Paging

open scoped NNReal

/-- **The working set of a process.** At nonnegative process time `t` and parameter `τ`,
`workingSet refs t τ` consists of the distinct pages referenced during `(t - τ, t]`.
`workingSetSize` counts those pages, using an extended natural number that agrees with the
ordinary count for finite working sets and is infinity otherwise. The left endpoint uses real
subtraction, so a reference at time zero is included when `τ > t`.

The ideal policy `policy` keeps exactly the working set resident at every instant. A page
with latest reference time `s ≤ t` is resident exactly while its age is less than `τ`, and
leaves memory at age `τ` unless referenced again. The latest-reference hypothesis is needed
only for these recency and expiration characterizations, not for the working-set definition.

Source: P. J. Denning, "The working set model for program behavior", Communications of the ACM
11(5) (1968), Section 3, Figure 2 and equation (1). Denning uses `(t - τ, t)`; the half-open
window here includes the right endpoint and excludes the left, making adjacent-window unions
exact. The decomposition requires its dividing process time to be nonnegative. -/
theorem_wanted workingSet_specification {Page : Type*} (refs : ℝ≥0 → Set Page)
    (resident : ℝ≥0 → ℝ≥0 → Set Page)
    (policy : ∀ t τ : ℝ≥0, resident t τ = workingSet refs t τ) :
    (∀ (t τ : ℝ≥0) (p : Page),
      p ∈ workingSet refs t τ ↔
        ∃ s : ℝ≥0, (s : ℝ) ∈ Set.Ioc ((t : ℝ) - (τ : ℝ)) (t : ℝ) ∧ p ∈ refs s) ∧
    (∀ t τ : ℝ≥0, workingSetSize refs t τ = (workingSet refs t τ).encard) ∧
    (∀ t τ : ℝ≥0, (workingSet refs t τ).Finite →
      workingSetSize refs t τ = ((workingSet refs t τ).ncard : ℕ∞)) ∧
    (∀ (p : Page) (s t τ : ℝ≥0),
      IsGreatest {u : ℝ≥0 | u ≤ t ∧ p ∈ refs u} s →
        (p ∈ resident t τ ↔ t - s < τ)) ∧
    (∀ (p : Page) (s τ : ℝ≥0),
      IsGreatest {u : ℝ≥0 | u ≤ s + τ ∧ p ∈ refs u} s →
        p ∉ resident (s + τ) τ) ∧
    (∀ (t τ₁ τ₂ : ℝ≥0), τ₁ ≤ t →
      workingSet refs t (τ₁ + τ₂) =
        workingSet refs t τ₁ ∪ workingSet refs (t - τ₁) τ₂)

end Cslib.Algorithms.Lean.Online.Paging
