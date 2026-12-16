/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.ExpectedUtility.TimeLotteries

/-!
# Stochastic impatience forces risk seeking over time lotteries

The definitions are in `Domains.Economics.ExpectedUtility.TimeLotteries`.
-/

@[expose] public section

namespace MathlibExt.Economics.ExpectedUtility.TimeLotteries

/-- **Stochastic impatience forces risk seeking over time lotteries.** Let `[w, b] ⊂ ℝ₊₊` with
`w < b` be the prizes and `T` the dates, and let `≿` be a complete and transitive relation on the
simple lotteries over `[w, b] × T`; in discrete time assume that `T` has at least three elements and
the rich-outcomes condition `δ_(b,t+1) ≻ δ_(w,t−1)`. If `≿` satisfies Axioms 1–5 (outcome
monotonicity, impatience, no future bias, independence and continuity in the topology of weak
convergence) and stochastic impatience, then it is risk seeking over time lotteries.

The prize interval is read as nondegenerate, `w < b`, as the source's proof uses (Appendix C.1,
Claim 1).

Independence is `SatisfiesIndependence` of
`Domains.Economics.ExpectedUtility.VonNeumannMorgenstern`, whose mixture weights range over
`(0, 1]`; the source's `λ ∈ (0, 1)` differs only by the trivial weight `1`.

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 3, p. 11 of the accepted version, Theorem 1, and Appendix C.1,
proof of Theorem 1)][dejarnette2020time]. -/
public theorem_wanted riskSeekingOverTimeLotteries_of_stochasticImpatience {w b : ℝ} (hw : 0 < w)
    (hwb : w < b) {T : Set ℝ} (hT : IsDateSet T) (R : Lottery w b T → Lottery w b T → Prop)
    (hR : IsPreferenceRelation R) (hdisc : IsDiscreteDates T → 3 ≤ T.encard ∧ HasRichOutcomes R)
    (h₁ : OutcomeMonotone R) (h₂ : Impatient R) (h₃ : NoFutureBias R)
    (h₄ : SatisfiesIndependence R) (h₅ : IsContinuousPreference R)
    (hSI : StochasticImpatience R) : RiskSeekingOverTimeLotteries R

end MathlibExt.Economics.ExpectedUtility.TimeLotteries
