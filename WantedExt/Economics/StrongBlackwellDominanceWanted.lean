/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.SignalStrengthening
public import Mathlib.Topology.Order.Compact

@[expose] public section

open scoped Set

namespace MathlibExt.Economics.StrongBlackwellDominanceWanted

open Domains.Economics.SignalStrengthening

/-- **Strong Blackwell dominance is reveal-or-refine.** On a nonempty finite state space,
fix a full-support prior `μ`, with `μ ω > 0` and `∑ ω, μ ω = 1`, and use Lebesgue measure
on `[0, 1]` conditional on each state. A decision problem is a nonempty compact set
`A ⊆ (Ω → ℝ)` of payoff vectors: this represents compact action spaces with utilities
continuous in the action, by taking their payoff-vector image. Its signal value is
`∑ s ∈ π.realizations, max a ∈ A, ∑ ω, μ ω * p(s | ω) * a ω`, with the maximum written
as `sSup`; null realizations contribute zero. A class is discriminating if each pair of
distinct states has a problem in the class with no action optimal at both states.

Write `V_𝒟` for value dominance in every problem in `𝒟`, and `B` for value dominance in
all decision problems. A signal reveals-or-refines another if every positive-probability
realization either has positive conditional probability in at most one state or is contained
in a realization of the other signal modulo a `μ`-null set. For every discriminating class,
`strengthening V_𝒟` is exactly reveal-or-refine; in particular `strengthening B` is this
same relation. If reveal-or-refine fails, there is an auxiliary signal `πh` with
`π.join πh = πh` such that `π'.join πh` has strictly higher value than `πh` in some problem
in the class and at least its value in every decision problem. Join equality is literal.

Source: B. Brooks, A. Frankel and E. Kamenica, *Comparisons of signals*,
American Economic Review 114(9) (2024), 2981–3006,
https://doi.org/10.1257/aer.20230430: Section II.B, Theorem 1 (p. 2987) and the
strengthened converse following its proof (p. 2988); Section IV, Theorem 1′ (p. 2994). -/
theorem_wanted strongBlackwellDominance_iff_revealOrRefine
    (Ω : Type*) [Fintype Ω] [Nonempty Ω]
    (μ : Ω → ℝ) (hμ_pos : ∀ ω, 0 < μ ω) (hμ_sum : ∑ ω, μ ω = 1) :
    (∀ (𝒟 : Set (DecisionProblem Ω)), IsDiscriminating Ω 𝒟 →
      (∀ π π' : Signal Ω,
        strengthening Ω (valueDominates Ω μ 𝒟) π π' ↔ revealOrRefine Ω μ π π') ∧
      (∀ π π' : Signal Ω, ¬ revealOrRefine Ω μ π π' →
        ∃ πh : Signal Ω, Signal.join Ω π πh = πh ∧
          (∃ D ∈ 𝒟, signalValue Ω μ D πh <
            signalValue Ω μ D (Signal.join Ω π' πh)) ∧
          (∀ D : DecisionProblem Ω, signalValue Ω μ D πh ≤
            signalValue Ω μ D (Signal.join Ω π' πh)))) ∧
    strengthening Ω (blackwellDominates Ω μ) = revealOrRefine Ω μ

end MathlibExt.Economics.StrongBlackwellDominanceWanted
