/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Coins
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Constants
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Cor43
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Cor43Finite
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Expectation
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Iterate
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.MeetCoins
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.PolyBounds
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Polynomial
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Round
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.RoundLaw
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.RoundLemma
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.RoundProbabilities
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.Sparsify
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.TrackerEffects
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.TrackerLinks
public import MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching.TrackerMeans

/-!
# Sparsified pseudorandom matchings by a Rödl nibble

This module collects the development towards Corollary 4.3 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618: an `r`-uniform linear `n`-vertex hypergraph whose vertex degrees are all
`(1 ± κ) D` with `D ≥ n ^ (1 / 100)` has, for every family `F` of at most `n ^ (2 log n)`
vertex sets, a matching `M` with `|S \ V(M)| = (γ ± 4κ) |S|` for every `S ∈ F` of size at
least `D ^ (1 / 20)`.

The proof replaces the Ehard–Glock–Joos theorem used in the paper by a direct nibble with
equalising coins, run for a constant number of rounds, followed by a random deletion of the
matching edges. Each round is analysed on its own finite product of coins, so no probability
spans two rounds.

* `PseudorandomMatching.Round`: the deterministic part of one round and its counting bounds.
* `PseudorandomMatching.Coins`: probabilities of coin patterns, the union bound, and the
  equalising-coin probability.
* `PseudorandomMatching.RoundLaw`: the law of the coins of a round, and the exact probabilities
  that an edge survives the round or joins its matching.
* `PseudorandomMatching.Expectation`: the expected weight of the round matching, the expected
  surviving weight and the expected degrees after a round.
* `PseudorandomMatching.Polynomial`: the Kim–Vu inequality for quadratic polynomials in coins.
* `PseudorandomMatching.PolyBounds`: bounds on expected partial derivatives and the resulting
  tail bound.
* `PseudorandomMatching.MeetCoins`: the coins meeting part of an edge, their total probability
  and the probability that none of them fires.
* `PseudorandomMatching.TrackerLinks`, `TrackerMeans`, `TrackerEffects`: the tracker
  polynomials of a round, their means and their partial derivatives.
* `PseudorandomMatching.RoundProbabilities`, `RoundLemma`: the tail bounds for the trackers and
  the existence of a good outcome of one round (`round_lemma`).
* `PseudorandomMatching.Iterate`: `T` rounds of the nibble (`nibble_iterate`).
* `PseudorandomMatching.Sparsify`: random deletion of the edges of a matching (`sparsify`).
* `PseudorandomMatching.Constants`, `Cor43Finite`: the choice of constants and the finite form
  of Corollary 4.3 (`cor43_finite`).
* `PseudorandomMatching.Cor43`: Corollary 4.3 itself, `cor_4_3 : Cor43Statement`.
-/
