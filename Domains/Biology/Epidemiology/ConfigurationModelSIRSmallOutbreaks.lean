/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ConfigurationModelSIRSimple

/-!
# Small outbreaks below threshold

Janson, Luczak and Windridge (2014), Theorems 2.9(i) and 2.10: for the Markovian SIR epidemic
on the configuration multigraph, or on the uniform simple graph under (G1), with `o(n)` initial
infectives and `R₀ ≤ 1`, the epidemic infects `o_p(n)` initially susceptible vertices.

The proof given here is different from theirs. It runs the discrete jump chain of the
epidemic with the matching revealed as the epidemic runs, not their continuous-time
martingales. Their time change multiplies all the rates out of a state by one factor, so it
leaves the jump chain unchanged, and the proof here needs no time change.

* `tendsto_epidemicProb_false_of_R0_le_one` treats the multigraph.
  * The epidemic probability equals that of the annealed chain (`epidemicProb_false_eq_annFinal`).
  * The annealed chain's probability is at most that of a chain stopped after `J_n` firings
    (`annFinal_le_stopFinal`).
  * Martingale functions concentrate along the stopped chain by Chebyshev's inequality.
  * The analytic estimate `h_I < 0` on `(0, 1)` for `R₀ ≤ 1` (`hI_neg_of_R0_le_one`) rules out a
    stop with free infective half-edges.
* `eventually_card_simple_ge` shows that under (G1) the multigraph is simple with probability
  bounded away from `0`. This is Janson (2009), "The probability that a random multigraph is
  simple"; the proof here applies the lopsided local lemma
  (`lovasz_local_lemma_lopsided_finite`) to loops and pairs of parallel edges instead of his
  method of moments.
* `epidemicProb_true_le` transfers the multigraph bound to the simple graph.

## References

* S. Janson, M. Luczak and P. Windridge, *Law of large numbers for the SIR epidemic on a random
  graph with given degrees*, arXiv:1308.5493v3: Theorem 2.9, p. 8; Theorem 2.10, p. 9; the
  epidemic with the edges revealed as it spreads, Section 2, p. 5; the time change, Section 3,
  p. 13.
* S. Janson, *The probability that a random multigraph is simple*, arXiv:math/0609802v1,
  Corollary 1.2, p. 3.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

open Filter Topology ProbabilityTheory

/-- **Small outbreaks below threshold** (Janson, Luczak and Windridge 2014, Theorems 2.9(i)
and 2.10). Assume the degree conditions (D1)–(D6) (`Conditions`), `β > 0`, `ρ ≥ 0`,
`α_I = μ_I = 0`, that for every `n ≥ 1` some initially infective vertex has nonzero degree, and
for the simple graph (`simple = true`) also (G1) (`SquareSumBound`). If `R₀ ≤ 1` (so in
particular `(p_k)` has a finite second moment; `R₀` takes values in `[0, ∞]`), then for every
`ε > 0` the probability that more than `ε n` of the initially susceptible vertices ever get
infected (`n_S - S_∞ > ε n`) tends to `0`, on the configuration multigraph (`simple = false`) or
on the uniform simple graph (`simple = true`). (`hQ` records that each epidemic rate matrix is a
rate matrix.)

The hypothesis `_hinf` is unused: the bound holds without an initially infective vertex of
nonzero degree.

Source: Janson, Luczak and Windridge (2014), Theorems 2.9 and 2.10. -/
theorem tendsto_epidemicProb_large_of_R0_le_one (d : (n : ℕ) → Fin n → ℕ)
    (x₀ : (n : ℕ) → Fin n → Fin 3) (p : ℕ → ℝ) (αS αR lam μ μS μR β ρ : ℝ)
    (hcond : Conditions d x₀ p αS 0 αR lam μ μS 0 μR ρ)
    (hβ : 0 < β) (hρ : 0 ≤ ρ) (_hinf : ∀ n, 0 < n → ∃ i, x₀ n i = 1 ∧ 0 < d n i)
    (simple : Bool) (hG1 : simple = true → SquareSumBound d)
    (hQ : ∀ n (σ : Matching (d n)), IsRateMatrix (sirRateMatrix (mult σ) β ρ))
    (hR0 : R0 αS μ β ρ p ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => epidemicProb (d n) simple β ρ (hQ n) (x₀ n) fun path =>
      ε * n < (count 0 (x₀ n) : ℝ) - finalSusceptible path) atTop (𝓝 0) := by
  have hfalse := tendsto_epidemicProb_false_of_R0_le_one d x₀ p αS αR lam μ μS μR β ρ hcond hβ
    hρ hQ hR0 ε hε
  cases simple
  · exact hfalse
  · obtain ⟨c, hc, hev⟩ := eventually_card_simple_ge hcond.μ_pos hcond.tendsto_card_div (hG1 rfl)
    have hlim : Tendsto (fun n : ℕ => epidemicProb (d n) false β ρ (hQ n) (x₀ n) (fun path =>
        ε * n < (count 0 (x₀ n) : ℝ) - finalSusceptible path) / c) atTop (𝓝 0) := by
      simpa using hfalse.div_const c
    refine squeeze_zero' (Eventually.of_forall fun n => epidemicProb_nonneg _ _ _ _ _ _ _) ?_ hlim
    filter_upwards [hev] with n hn
    exact epidemicProb_true_le (hQ n) (x₀ n) _ hc hn

end WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted
