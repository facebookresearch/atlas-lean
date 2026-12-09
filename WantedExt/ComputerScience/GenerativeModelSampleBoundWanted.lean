/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.MDP.GenerativeModel

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace Cslib.Algorithms.Lean.MarkovDecision.Simplex

universe u v w

/-- **Generative-model sample bound (restricted, non-minimax).** There is a universal
constant `c > 0` such that `n ≥ c (|S| + log (|S||A|/δ)) / η²` independent next-state samples
per row give simultaneous empirical transition-row `L¹` error at most `η` with probability
at least `1 - δ`, for `0 < η ≤ 2` and `0 < δ < 1`. On every such accurate outcome, the optimal
action-value error is at most `Rmax γη/(1-γ)²` for rewards in `[0,Rmax]` and `0 ≤ γ < 1`.
The original and empirical optimal state values lie in `[0,Rmax/(1-γ)]`. Taking `Rmax = 1`
gives the normalized-reward statement. States and actions are finite and nonempty; samples
are measurable and independent within each row, with the true next-state marginal law.

Source: A. Agarwal, K. Brantley, N. Jiang, S. M. Kakade and W. Sun, *Reinforcement Learning: Theory
and Algorithms* (27 June 2026), §2.1, Lemmas 2.2–2.3 and Proposition 2.1.
https://rltheorybook.github.io/rltheorybook_ABJKS.pdf
For rewards in $[0,1]$, $0<\epsilon<1/(1-\gamma)$ and $0<\delta<1$, Proposition 2.1 assumes at least
$c|S|\log(c|S||A|/\delta)/((1-\gamma)^4\epsilon^2)$ samples per pair. It does not state the additive
threshold or the arbitrary reward scale here. The normalized probability bound is proved by
`measureReal_empiricalMDP_accurate`. -/
theorem_wanted generativeModelSampleBound :
    ∃ c : ℝ, 0 < c ∧
      ∀ {S : Type u} {A : Type v} {Ω : Type w}
        [Fintype S] [Nonempty S] [DecidableEq S] [Fintype A] [Nonempty A]
        [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
        (μ : Measure Ω) [IsProbabilityMeasure μ]
        (M : MDP S A ℝ) (hM : M.Stochastic) (n : ℕ) (hn : 0 < n)
        (X : S → A → Fin n → Ω → S)
        (hX : ∀ s a i, Measurable (X s a i))
        (hI : ∀ s a, iIndepFun (X s a) μ)
        (hp : ∀ s a i y, μ.real (X s a i ⁻¹' {y}) = M.prob s a y)
        (γ η δ Rmax : ℝ) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
        (hr : ∀ s a, 0 ≤ M.reward s a ∧ M.reward s a ≤ Rmax)
        (hη : 0 < η) (hη₂ : η ≤ 2) (hδ : 0 < δ) (hδ₁ : δ < 1)
        (hsize : c * ((Fintype.card S : ℝ) +
          Real.log ((Fintype.card S : ℝ) * Fintype.card A / δ)) / η ^ 2 ≤ (n : ℝ)),
        let M' := fun ω => empiricalMDP M (fun s a i => X s a i ω)
        let hM' := fun ω => empiricalMDP_stochastic M (fun s a i => X s a i ω) hn
        let G : Set Ω := {ω | ∀ s a, ∑ y, |(M' ω).prob s a y - M.prob s a y| ≤ η}
        1 - δ ≤ μ.real G ∧
          (∀ ω, ω ∈ G → ∀ s a,
            |qValue (M' ω) γ (optimalValue (M' ω) γ (hM' ω) hγ₀ hγ₁) s a -
              qValue M γ (optimalValue M γ hM hγ₀ hγ₁) s a| ≤
                Rmax * γ * η / (1 - γ) ^ 2) ∧
          ∀ ω s,
            optimalValue M γ hM hγ₀ hγ₁ s ∈ Set.Icc 0 (Rmax / (1 - γ)) ∧
            optimalValue (M' ω) γ (hM' ω) hγ₀ hγ₁ s ∈ Set.Icc 0 (Rmax / (1 - γ))

end Cslib.Algorithms.Lean.MarkovDecision.Simplex

end
