/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.Finance.OptimalRelativeArbitrage

/-!
# The wealth of the market portfolio is proportional to the total capitalization

The definitions are in `Domains.Economics.Finance.OptimalRelativeArbitrage`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Domains.Economics.Finance.OptimalRelativeArbitrage

/-- **The wealth of the market portfolio is proportional to the total capitalization.** Let
`n ≥ 1` and let `X` be a capitalization process started at `x` in the orthant, for coefficients `b`
and `s` continuous on the orthant. Then every wealth process `V` of the market portfolio from an
initial capital `v` satisfies, almost surely, `V(t) = v (X_1(t) + ⋯ + X_n(t)) / (x_1 + ⋯ + x_n)`
for all `t`.

Source: [D. Fernholz and I. Karatzas, *On optimal arbitrage* (Section 3.1, after equation (3.2):
"Clearly V^{v,μ}(·) = vX(·)/X(0)")][fernholz2010optimal]. -/
public theorem_wanted marketPortfolio_wealth_eq {n : ℕ} [NeZero n] {Ω : Type*}
    {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 mΩ)
    (W : Fin n → ℝ≥0 → Ω → ℝ) {b : (Fin n → ℝ) → Fin n → ℝ}
    {s : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} (hb : ContinuousOn b (orthant n))
    (hs : ContinuousOn s (orthant n)) {x : Fin n → ℝ} (hx : x ∈ orthant n)
    {X : ℝ≥0 → Ω → Fin n → ℝ} (hX : IsCapitalizationProcess P F W b s x X) {v : ℝ}
    {V : ℝ≥0 → Ω → ℝ} (hV : IsWealthProcess P F W b s X (marketPortfolio X) v V) :
    ∀ᵐ ω ∂P, ∀ t, V t ω = v * (∑ i, X t ω i) / ∑ i, x i

end Domains.Economics.Finance.OptimalRelativeArbitrage
