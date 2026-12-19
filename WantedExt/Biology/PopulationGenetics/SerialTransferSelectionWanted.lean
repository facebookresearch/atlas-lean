/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.SerialTransferSelection
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# Fixation probability of a beneficial mutation under serial transfer

In the serial-transfer model of
`Domains.Biology.PopulationGenetics.SerialTransferSelection`, with moderately strong selection
`ϱ_N ∼ N^{-b}`, `b ∈ (0, 1/2)`, and one mutant at day `0`:

* the expected number of mutants after one day exceeds `1` by `∼ ϱ_N log γ / r`;
* the probability of fixation is `∼ ϱ_N C(γ) / r` with `C(γ) = γ log γ / (γ - 1)`;
* the sweep is fast: for every `δ > 0` and all large `N`, the mutation is neither fixed nor lost
  after `ϱ_N^{-1-3δ}` days with probability at most `(7/8)^{ϱ_N^{-δ}}`.

## References

* A. González Casanova, N. Kurt, A. Wakolbinger and L. Yuan, *An individual-based model for the
  Lenski experiment, and the deceleration of the relative fitness*, Stochastic Process. Appl. 126
  (2016), 2211–2252, <https://doi.org/10.1016/j.spa.2016.01.009>; read as the preprint
  arXiv:1505.01751v4, whose numbering is used: Proposition 2.8 and Theorem 2.9; the published
  text was not checked.
-/

@[expose] public section

namespace WantedExt.Biology.PopulationGenetics.SerialTransferSelectionWanted

open MeasureTheory ProbabilityTheory Filter Asymptotics
open Domains.Biology.PopulationGenetics.SerialTransferSelection

/-- **Selective advantage, fixation probability and duration of the sweep.** Let `r > 0`,
`γ > 1`, let `ϱ_N ≥ 0` with `ϱ_N ∼ N^{-b}` for some `b ∈ (0, 1/2)`, and for every `N ≥ 2` let `K^N`
be the Markov chain of the numbers of mutants at the start of the days (`IsDayChain`), started at
one mutant. Then, as `N → ∞`,

1. `E[K^N_1] - 1 ∼ ϱ_N log γ / r`;
2. `P(∃ i, K^N_i = N) ∼ ϱ_N C(γ) / r` with `C(γ) = γ log γ / (γ - 1)`;
3. for every `δ > 0` and all large `N`, with `τ^N` the first day `i ≥ 1` with `K^N_i ∈ {0, N}`,
   `P(τ^N > ϱ_N^{-1-3δ}) ≤ (7/8)^{ϱ_N^{-δ}}`.

`ϱ_N ≥ 0` is the source's assumption (Section 2.1.3); it is not needed for these asymptotics.

Source: González Casanova, Kurt, Wakolbinger and Yuan (2016), Proposition 2.8 and Theorem 2.9. -/
theorem_wanted selective_advantage_and_fixation {r γ : ℝ} (hr : 0 < r) (hγ : 1 < γ)
    (ϱ : ℕ → ℝ) (_hϱ0 : ∀ N, 0 ≤ ϱ N) {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2)
    (hϱ : ϱ ~[atTop] fun N : ℕ => (N : ℝ) ^ (-b)) (Ω : ℕ → Type)
    [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N)) [∀ N, IsProbabilityMeasure (P N)]
    (K : ∀ N, ℕ → Ω N → ℕ) (hK : ∀ N, 2 ≤ N → IsDayChain r (ϱ N) γ N 1 (P N) (K N)) :
    ((fun N : ℕ => ∫ ω, (K N 1 ω : ℝ) ∂P N - 1) ~[atTop] fun N : ℕ => ϱ N * Real.log γ / r) ∧
    ((fun N : ℕ => (P N {ω | ∃ i, K N i ω = N}).toReal) ~[atTop]
      fun N : ℕ => ϱ N * (γ * Real.log γ / (γ - 1)) / r) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop,
      P N {ω | ∀ i : ℕ, 1 ≤ i → (i : ℝ) ≤ ϱ N ^ (-1 - 3 * δ) → K N i ω ≠ 0 ∧ K N i ω ≠ N} ≤
        ENNReal.ofReal ((7 / 8 : ℝ) ^ (ϱ N ^ (-δ)))

end WantedExt.Biology.PopulationGenetics.SerialTransferSelectionWanted
