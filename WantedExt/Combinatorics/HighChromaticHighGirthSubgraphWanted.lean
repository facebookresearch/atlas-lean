/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# High-chromatic graphs contain high-girth subgraphs
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.HighChromaticHighGirthSubgraphWanted

/-- Erdős Problem 108 (finite version): for every `r ≥ 4` and `k ≥ 2` there is a
finite bound `f` such that every finite graph of chromatic number at least `f`
has a subgraph of extended girth at least `r` and chromatic number at least `k`.
Extended girth (`⊤` for acyclic graphs) faithfully models infinite girth. -/
noncomputable def conjecture : Prop :=
  ∀ r k : ℕ, 4 ≤ r → 2 ≤ k →
    ∃ f : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      (f : ℕ∞) ≤ G.chromaticNumber →
      ∃ H : G.Subgraph,
        (r : ℕ∞) ≤ H.coe.egirth ∧
        (k : ℕ∞) ≤ H.coe.chromaticNumber

/--
Resolved false: The registered target is externally resolved. Repo: for all r>=4, k>=2 exists f
such that every finite graph with chromatic number >= f has a subgraph with egirth >= r and
chromatic number >= k. Take r=5, k=4: a girth->=5 subgraph of a triangle-free graph is C4-free,
hence 3-colourable; with arbitrarily large chromatic number available, no f exists. Refuted.
This records external mathematics; no external Lean proof was replayed or imported by this
migration. Source: T. Nguyen, B. Walczak, "On the solution to the Erdos-Hajnal problem on
high-girth high-chromatic subgraphs", arXiv:2609.40192 (expert exposition, improves 6 to 3;
finite graphs), https://arxiv.org/abs/2609.40192; Erdos Problems #108,
https://www.erdosproblems.com/108. Moved from
`OpenConjectures/Combinatorics/HighChromaticHighGirthSubgraph`.
-/
public theorem_wanted conjecture_refuted : ¬ conjecture

end MathlibExt.Combinatorics.HighChromaticHighGirthSubgraphWanted
