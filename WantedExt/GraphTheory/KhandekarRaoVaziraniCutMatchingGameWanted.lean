/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Log
public import MathlibExt.GraphTheory.CutMatchingGame

/-!
# Random-projection strategies for the cut-matching game

Khandekar, Rao and Vazirani choose each bisection by projecting the current random-walk
distributions onto a random direction. Their potential argument produces, with high probability,
a fixed realization that defeats every matching-player response in a logarithmic-squared number
of rounds. The declaration below records that game-theoretic consequence in the existing fixed-
strategy model.
-/

@[expose] public section

namespace WantedExt.GraphTheory.KhandekarRaoVaziraniCutMatchingGame

/-- **Random-projection cut strategies win in logarithmic-squared rounds.** There is a universal
constant `C` such that, for every even `n ≥ 2` and every `n`-vertex set, some horizon
`T ≤ C * (⌊log₂ n⌋ + 1)²` and some cut-player strategy force terminal edge expansion at least
`1 / 2`, whatever perfect matchings the matching player returns.

The source obtains the strategy by random projections and proves this guarantee with high
probability. Since `Game` records fixed strategies rather than probability distributions, `cut`
is the successful realization whose existence follows from that result. The added `1` in the
explicit natural-number bound only totalizes the logarithm and does not change the stated
`O(log² n)` rate for `n ≥ 2`.

Source: R. Khandekar, S. Rao and U. Vazirani, *Graph Partitioning using Single Commodity Flows*,
STOC 2006, Section 3, FIND BISECTION and the mixing criterion, printed p. 386; Lemmas 3.1–3.3 and
the high-probability `O(log² n)` conclusion, printed pp. 386–387. -/
public theorem_wanted randomProjectionCutStrategiesWin :
    ∃ C : ℕ, 0 < C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (n : ℕ)
        (hcard : Fintype.card V = n) (heven : Even n) (hn : 2 ≤ n),
        ∃ T : ℕ, T ≤ C * (Nat.log 2 n + 1) ^ 2 ∧
          ∃ cut : CutPlayer V n,
            (cutMatchingGame V n T hcard heven hn).Wins cut ((1 : ℝ) / 2)

end WantedExt.GraphTheory.KhandekarRaoVaziraniCutMatchingGame
