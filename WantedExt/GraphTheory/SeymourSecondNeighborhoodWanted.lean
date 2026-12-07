/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Filter

/-!
# Seymour's second out-neighborhood inequality

Second out-neighbors are vertices at directed distance exactly two. A vertex reachable by
several two-edge walks is still counted once, and a vertex reached in one edge does not count.
-/

namespace WantedExt.GraphTheory.SeymourSecondNeighborhood

open Classical in
/-- Seymour's second-neighborhood conjecture asserts that every finite nonempty oriented graph
has a vertex with at least as many second out-neighbors as first out-neighbors. The graph has
neither loops nor opposite arcs. The second neighborhood excludes the starting vertex and all
first out-neighbors; a sink has both neighborhoods empty.

OpenAI's preprint [*A proof of Seymour's second-neighborhood
conjecture*](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026/paper.pdf)
claims a proof in Theorem 1.1 (§1, p. 1) and credits Dean and Latka with recording the
conjecture. This declaration states the conjecture without a Lean proof.

The [relational comparator](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SeymourSecondNeighborhood.lean#L10-L35)
informs the statement encoding; this version uses Mathlib's `Digraph` directly. -/
public theorem_wanted seymourSecondOutNeighborhood {V : Type*} [Fintype V] [Nonempty V]
    (G : Digraph V) (loopless : ∀ v, ¬ G.Adj v v)
    (asymmetric : ∀ ⦃u v⦄, G.Adj u v → ¬ G.Adj v u) :
    ∃ v : V, (Finset.univ.filter (G.Adj v)).card ≤
      (Finset.univ.filter fun w : V =>
        w ≠ v ∧ ¬ G.Adj v w ∧ ∃ u, G.Adj v u ∧ G.Adj u w).card

end WantedExt.GraphTheory.SeymourSecondNeighborhood
