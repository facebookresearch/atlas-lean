/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Statement

@[expose] public section

/-! # The upper half over measurable lottery rules

The frozen `Mechanism.IsAdmissible` (`Statement.lean`) asks for ex-post feasibility, integrability
of every own-report slice of allocations and payments, and joint integrability of payments, but
**not** joint measurability of `v ↦ M.alloc v i`. Slice integrability alone does not justify the
Fubini interchange `E[φᵢ(vᵢ) Qᵢ(vᵢ)] = E[φᵢ(vᵢ) allocᵢ(v)]` used to pass from per-buyer virtual
revenue to expected virtual surplus. The coverage contract's model is measurable lotteries.

`JQTheorem1UpperMeasurable` adds the standard hypothesis that each allocation coordinate is
jointly measurable. It is a separately named target; the frozen `JQTheorem1Upper` (over the
possibly larger frozen class) implies it, not conversely. The lower half is unaffected: its
witnesses are posted prices, whose allocations are indicators of measurable boxes. -/

open MeasureTheory

namespace MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing

/-- Upper-bound target proposition for the `IsBayesOptimalCandidate` class restricted to jointly
measurable allocation rules `∀ i, Measurable fun v => M.alloc v i`: for every finite independent
regular instance `μ`, every such candidate `M`, and every real `A` bounding `apRevenueAt μ p ≤
A` for all `p ≥ 0`, `M.revenue μ ≤ AnonymousPricingConstant.cStar * A`. -/
def JQTheorem1UpperMeasurable : Prop :=
  ∀ (n : ℕ) (μ : Fin n → Measure ℝ), (∀ i, IsRegular (μ i)) →
    ∀ (M : Mechanism n), M.IsBayesOptimalCandidate μ → (∀ i, Measurable fun v => M.alloc v i) →
      ∀ A : ℝ, (∀ p, 0 ≤ p → apRevenueAt μ p ≤ A) → M.revenue μ ≤ AnonymousPricingConstant.cStar * A

/-- The unrestricted upper-bound statement `JQTheorem1Upper` implies the measurable-allocation
version `JQTheorem1UpperMeasurable`. -/
theorem jqTheorem1UpperMeasurable_of_upper (h : JQTheorem1Upper) : JQTheorem1UpperMeasurable :=
  fun n μ hμ M hM _ A hA => h n μ hμ M hM A hA

end MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing
