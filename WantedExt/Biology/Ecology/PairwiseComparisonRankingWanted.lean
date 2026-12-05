/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.PairwiseComparisonRanking
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Rank changes in three-strategy games under the pairwise comparison process

In the pairwise comparison process with imitation function `f` and selection intensity `β`, a
population of `N` individuals plays a `3 × 3` matrix game `A`; when only two strategies `i` and
`j` are present and `k` individuals play `i`, the payoff advantage of `i` over `j` is
`Domains.Biology.Ecology.PairwiseComparisonRanking.matrixAdvantage A N i j k`, and
`ρ i j = fixation f β N (matrixAdvantage A N i j)` is the fixation probability of a single `i`
mutant in a resident `j` population. With rare mutations, Wu, García, Hauert and Traulsen take
the abundances of the three strategies to be the stationary distribution `z(β)` of the embedded
chain `embeddedChain μ ρ` on the monomorphic states, which exists and is unique when `f` is
strictly increasing with limit `0` at `-∞`, `N ≠ 0` and `0 < μ ≤ 1`
(`Domains.Biology.Ecology.PairwiseComparisonRanking.existsUnique_stationary_matrix_game`).

Wu, García, Hauert and Traulsen construct, for every imitation function `f` with `f' > 0`
everywhere that is twice continuously differentiable with limits `0` at `-∞` and `1` at `∞`,
every `β* > 0` and every large enough `N`, a game whose stationary distribution is uniform at
`β = 0` and in the limit `β → ∞`, and in which two strategies exchange their ranks at `β*`.

## Main statements

* `exists_rank_change_three_strategy`: Theorem 1 of Wu, García, Hauert and Traulsen.

## References

* B. Wu, J. García, C. Hauert and A. Traulsen, *Extrapolating weak selection in evolutionary
  games*, PLoS Comput. Biol. 9 (2013) e1003381, Results ("Games with three strategies",
  Theorem 1), Methods, and Supporting Information, Sections 4 and 5 (the construction and
  Lemmas 1–6).
-/

@[expose] public section

namespace WantedExt.Biology.Ecology.PairwiseComparisonRankingWanted

open Filter Matrix Set
open scoped Topology
open Domains.Biology.Ecology.PairwiseComparisonRanking (embeddedChain fixation matrixAdvantage)

/-- **Rank changes at a chosen selection intensity in three-strategy matrix games.** Let `f` be an
imitation function with `f'(x) > 0` for every `x`, twice continuously differentiable, with
`f(x) → 0` as `x → -∞` and `f(x) → 1` as `x → ∞`, and let `0 < μ ≤ 1` and `β* > 0`. Then for
every large enough population size `N` there is a `3 × 3` payoff matrix `A` with the following
property. For each selection intensity `β`, let `ρ i j = fixation f β N (matrixAdvantage A N i j)`
be the fixation probability of a single `i` mutant in a resident `j` population of the pairwise
comparison process, and let `z(β)` be the stationary distribution of the embedded chain
`embeddedChain μ ρ`: `z(β) ≥ 0`, `∑ i, z(β) i = 1` and `z(β) ᵥ* embeddedChain μ ρ = z(β)`. As
`f' > 0` makes `f` strictly increasing (`strictMono_of_deriv_pos`), it exists and is unique by
`Domains.Biology.Ecology.PairwiseComparisonRanking.existsUnique_stationary_matrix_game`. Then
`z(0)` is the uniform distribution `(1/3, 1/3, 1/3)`, `z(β)` tends to it as `β → ∞`, and two
strategies `i`, `j` change rank at `β*`: for some `ε > 0`, `z(β) i < z(β) j` for
`β* - ε < β < β*` and `z(β) j < z(β) i` for `β* < β < β* + ε`.

Wu, García, Hauert and Traulsen state Theorem 1 for strictly increasing, twice differentiable
imitation functions (Results, "Games with three strategies"); their Methods assume `g'(x) > 0`
for every `x`, continuous differentiability, twice continuous for the proof of Theorem 1, and
the limits `0` at `-∞` and `1` at `∞`, and the proof uses `g' > 0` (Supporting Information,
Section 5.1, Lemma 1). These are the hypotheses here.

Source: B. Wu, J. García, C. Hauert and A. Traulsen, "Extrapolating weak selection in
evolutionary games", PLoS Comput. Biol. 9 (2013) e1003381, Results, "Games with three
strategies", Theorem 1, and Methods; the proof by construction is in the Supporting Information,
Sections 4 and 5. -/
public theorem_wanted exists_rank_change_three_strategy {f : ℝ → ℝ}
    (hderiv : ∀ x, 0 < deriv f x) (hf : ContDiff ℝ 2 f) (hbot : Tendsto f atBot (𝓝 0))
    (htop : Tendsto f atTop (𝓝 1)) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) {βstar : ℝ}
    (hβ : 0 < βstar) :
    ∀ᶠ N in atTop, ∃ A : Matrix (Fin 3) (Fin 3) ℝ, ∀ z : ℝ → Fin 3 → ℝ,
      (∀ β, (∀ i, 0 ≤ z β i) ∧ ∑ i, z β i = 1 ∧
        z β ᵥ* embeddedChain μ (fun i j => fixation f β N (matrixAdvantage A N i j)) = z β) →
      z 0 = (fun _ => 1 / 3) ∧ Tendsto z atTop (𝓝 fun _ => 1 / 3) ∧
        ∃ i j : Fin 3, ∃ ε > 0, (∀ β ∈ Ioo (βstar - ε) βstar, z β i < z β j) ∧
          ∀ β ∈ Ioo βstar (βstar + ε), z β j < z β i

end WantedExt.Biology.Ecology.PairwiseComparisonRankingWanted
