/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.SignalStrengthening

@[expose] public section

open scoped Set

namespace MathlibExt.Economics.StrengthenedComparisonsWanted

open Domains.Economics.SignalStrengthening

/-- **Strengthened sufficiency, martingale and Lehmann comparisons coincide.** On a nonempty
finite state space, fix a full-support prior `μ`, with `μ ω > 0` and `∑ ω, μ ω = 1`, and use
the signal model of `Domains.Economics.SignalStrengthening`: a signal is a finite partition of
`Ω × [0, 1]`, `Pr(s | ω)` is the Lebesgue measure of the section of a realization `s` at `ω` and
`Pr(s) = ∑ ω, μ ω * Pr(s | ω)`; a decision problem is a nonempty compact set of payoff vectors;
`B` is value dominance in every decision problem and `V_𝒟` value dominance in every problem of a
class `𝒟`; `O` is reveal-or-refine; and `P̄` is the strengthening of a relation `P`.

For a prior `ν`, the posterior after `s` is `ν ω * Pr(s | ω) / Pr(s)`, which is `0` when
`Pr(s) = 0`. The experiment of a signal is the distribution of its posterior under `μ`, and two
signals are Blackwell equivalent, `π ∼ π'`, when their experiments are equal. The signal `π` is
sufficient for `π'`, written `π S π'`, when `π ∨ π'` has the value of `π` in every decision
problem. It martingale dominates `π'`, written `π M π'`, when for every prior `ν` with
`ν ω > 0` and `∑ ω, ν ω = 1`, and every realization `s'` of `π'` with `Pr(s') > 0`, the sum over
the realizations `s` of `π` of `Pr(s ∩ s') / Pr(s')` times the posterior after `s` is the
posterior after `s'`, with probabilities and posteriors taken under `ν`. The belief coarsening
`C(π)` replaces each realization of `π` by the union of the realizations of `π` with the same
posterior under `μ`, so that the realizations of probability zero form one realization. For a
linear order on `Ω`, Lehmann's class consists of the decision problems that, for some linear
order on their payoff vectors, have a unique optimal action in each state, nondecreasing in the
state, such that moving an action farther from the optimal action of a state, on either side,
never raises its payoff in that state. Then:

1. `π S π'` if and only if `π ∨ π' ∼ π`;
2. `O ⊆ B̄ ⊆ S ⊆ M ⊆ B`;
3. if `P` is a relation on signals with `O ⊆ P ⊆ V_𝒟` for some discriminating class `𝒟`, then
   `P̄ = O`; in particular `S̄ = M̄ = B̄ = O`, and for each linear order on `Ω` for which
   Lehmann's class is discriminating, the strengthening of value dominance in that class is `O`;
4. `π M π'` if and only if `C(π) S π'`.

The order hypothesis `_hle` is the source's setting for Lehmann's class; the identity it
accompanies holds for every discriminating class.

Source: B. Brooks, A. Frankel and E. Kamenica, *Comparisons of signals*,
American Economic Review 114(9) (2024), 2981–3006,
https://doi.org/10.1257/aer.20230430, read in the authors' copy of March 2024: Section 2
(posteriors and Blackwell equivalence, p. 6), Section 4.1 (sufficiency and Remark 4.1, p. 11;
Remark 4.3, p. 12), Section 4.2 (the martingale relation, Remarks 4.5 and 4.6, pp. 14–15, with
Proposition 2 in Appendix A.2; Remark 4.7, p. 15), Section 4.3 (Lehmann's class and
discriminating classes, p. 16) and Section 5 (Theorem 1′, Lemma 1, Theorem 2 and Corollary 1,
pp. 17–18). -/
theorem_wanted strengthenedComparisons_coincide
    (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) (hμ_pos : ∀ ω, 0 < μ ω) (hμ_sum : ∑ ω, μ ω = 1) :
    (∀ π π' : Signal Ω,
      sufficient Ω μ π π' ↔ blackwellEquivalent Ω μ (Signal.join Ω π π') π) ∧
    ((∀ π π' : Signal Ω,
        revealOrRefine Ω μ π π' → strengthening Ω (blackwellDominates Ω μ) π π') ∧
      (∀ π π' : Signal Ω,
        strengthening Ω (blackwellDominates Ω μ) π π' → sufficient Ω μ π π') ∧
      (∀ π π' : Signal Ω, sufficient Ω μ π π' → martingaleDominates Ω π π') ∧
      (∀ π π' : Signal Ω, martingaleDominates Ω π π' → blackwellDominates Ω μ π π')) ∧
    ((∀ (P : Signal Ω → Signal Ω → Prop) (𝒟 : Set (DecisionProblem Ω)),
        IsDiscriminating Ω 𝒟 →
        (∀ π π' : Signal Ω, revealOrRefine Ω μ π π' → P π π') →
        (∀ π π' : Signal Ω, P π π' → valueDominates Ω μ 𝒟 π π') →
        strengthening Ω P = revealOrRefine Ω μ) ∧
      strengthening Ω (sufficient Ω μ) = revealOrRefine Ω μ ∧
      strengthening Ω (martingaleDominates Ω) = revealOrRefine Ω μ ∧
      strengthening Ω (blackwellDominates Ω μ) = revealOrRefine Ω μ ∧
      (∀ (le : Ω → Ω → Prop) (_hle : IsLinearOrder Ω le),
        IsDiscriminating Ω (lehmannClass Ω le) →
        strengthening Ω (valueDominates Ω μ (lehmannClass Ω le)) = revealOrRefine Ω μ)) ∧
    (∀ π π' : Signal Ω,
      martingaleDominates Ω π π' ↔ sufficient Ω μ (Signal.beliefCoarsening Ω μ π) π')

end MathlibExt.Economics.StrengthenedComparisonsWanted
