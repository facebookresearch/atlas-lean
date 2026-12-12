/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Words.MarkovPatternCounts.Survival

/-! # Exact generating functions for the stationary Markov word law -/

open PowerSeries Matrix
open MathlibExt.Combinatorics.Words.PatternOccurrenceMoments
open MathlibExt.Combinatorics.Words.MarkovPatternCounts

@[expose] public section

namespace WantedExt.Combinatorics.MarkovPatternCounts

/-- **Generating functions for overlapping Markov pattern counts.** For the stationary law
of a primitive finite Markov chain, fix a nonempty positive-mass pattern. The first end,
next gap, and next-gap survival series are `z^m p/D`, `1+(z-1)/D`, and `1/D`.
Exact positive counts factor as `R M^(r-1) U`; marking them by `u` gives `R U u/(1-u M)`.
The zero-count series is `(1-R)/(1-z)` and is included separately in the unrestricted series.
The denominators are formal inverses with unit constant coefficient. The resolvent term vanishes
when all transition rows equal the marginal law (`correction_bernoulli`).

Source: M. Régnier and W. Szpankowski, [*On Pattern Frequency Occurrences in a Markovian Sequence*](https://doi.org/10.1007/PL00009244), Algorithmica 22 (1998), Theorem 2.1, Eqs. (6)–(12) and §§3.1–3.2.

The zero-count survival identity itself is proved in `zero_count_survival`, and
`gap_survival_relation` proves `U(1-z)=1-M` for the actual laws. What remains is the
first-hit and next-gap convolution with the all-return series, and the finite-word
concatenation identity for positive counts. `solve_renewal` and `marked_counts` prove
the formal algebra from those identities. -/
theorem_wanted markov_pattern_count_generating_functions {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (π : V → ℝ) (P : V → V → ℝ) (H : Fin (m + 1) → V)
    (stationary : IsStationaryChain π P)
    (primitive : ∃ k : ℕ, 0 < k ∧ ∀ i j, 0 < ((Matrix.of P) ^ k) i j)
    (hp : 0 < markovProb π P H) :
    let A : PowerSeries ℝ := markovAutocorrelation P H
    let F := correction π P H
    let W := hitNumerator π P H
    let D := denominator A F W
    let R := firstEndSeries π P H
    let M := gapSeries π P H
    let U := gapSurvivalSeries π P H
    let T := countSeries π P H
    R = W * invOne D ∧ M = 1 + (X - 1) * invOne D ∧ U = invOne D ∧
      (∀ r : ℕ, 0 < r → T r = R * M ^ (r - 1) * U) ∧
      positiveCounts T = X * C (R * U) * invOne (1 - X * C M) ∧
      T 0 = (1 - R) * invOne (1 - X) ∧
      allCounts T = C (T 0) + X * C (R * U) * invOne (1 - X * C M)

end WantedExt.Combinatorics.MarkovPatternCounts
