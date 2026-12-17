/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Digraph.ReadabilityBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.Combinatorics.Digraph.ReadabilityBoundsBipReadabilityLeStrictP4NumberOfIsC4Free
public import MathlibExt.Combinatorics.Digraph.ReadabilityBoundsTendstoCardOverlapLabelingLtOfFinite
public import MathlibExt.Combinatorics.Digraph.ReadabilityBoundsTendstoCardBipOverlapLabelingLtOfFinite
public import MathlibExt.Combinatorics.Digraph.ReadabilityBoundsTendstoCardReadabilityLtDivLog
public import MathlibExt.Combinatorics.Digraph.ReadabilityBoundsTendstoCardBipReadabilityLtDivLog

/-!
# Readability and the HUB number of overlap graphs

Statements of Chikhi, Medvedev, Milanič and Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), about the readability of bipartite graphs and digraphs.

* For a finite bipartite graph, `hub R ≤ (bipGraph R).maxDegree` (Section 3.2, after
  Lemma 3.4).
* For a tree `T` (the graph `bipGraph R` on `S ⊕ P` is a tree, `S` and `P` finite),
  `bipReadability R ≤ p4Number R` (the inequality `r(T) ≤ t` of Theorem 3.1; the other
  inequality is `p4Number_le_bipReadability`).
* For a `C₄`-free `R` on finite `S` and `P`, `bipReadability R ≤ strictP4Number R` (the
  inequality `r(G) ≤ t` of Theorem 3.2; this is `bipReadability_le_strictP4Number_of_isC4Free`,
  proved in
  `MathlibExt.Combinatorics.Digraph.ReadabilityBoundsBipReadabilityLeStrictP4NumberOfIsC4Free`).
* Almost all balanced bipartite graphs with parts `Fin n`, and almost all digraphs on `Fin n`,
  have readability at least `c n / log n` for some `c > 0`; over a fixed finite alphabet, the
  graphs with an overlap labeling of length less than `c n` are a vanishing fraction for some
  `c > 0` (Theorem 4.1; the digraph case, `tendsto_card_overlapLabeling_lt_of_finite`, is
  proved in
  `MathlibExt.Combinatorics.Digraph.ReadabilityBoundsTendstoCardOverlapLabelingLtOfFinite`,
  `tendsto_card_bipOverlapLabeling_lt_of_finite` is proved in
  `MathlibExt.Combinatorics.Digraph.ReadabilityBoundsTendstoCardBipOverlapLabelingLtOfFinite`,
  `tendsto_card_readability_lt_div_log` is proved in
  `MathlibExt.Combinatorics.Digraph.ReadabilityBoundsTendstoCardReadabilityLtDivLog`,
  and `tendsto_card_bipReadability_lt_div_log` is proved in
  `MathlibExt.Combinatorics.Digraph.ReadabilityBoundsTendstoCardBipReadabilityLtDivLog`).
  A graph is a relation `Fin n → Fin n → Prop`, so there are `2 ^ (n ^ 2)` of them.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Digraph.OverlapReadability

open Filter Topology

universe u

/-- **Readability of trees: the upper bound.**
Let `S` and `P` be finite and let `R : S → P → Prop` be such that `bipGraph R` is a tree.
Then `bipReadability R ≤ p4Number R`.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616 (2015), Theorem 3.1 and Lemma 3.3. -/
public theorem_wanted bipReadability_le_p4Number_of_isTree {S P : Type u} [Finite S]
    [Finite P] (R : S → P → Prop) (hT : (bipGraph R).IsTree) :
    bipReadability R ≤ p4Number R

/-- **The HUB number is at most the maximum degree.** Let `R : S → P → Prop` be a finite
bipartite graph on the two parts `S` and `P`, with decidable adjacency on the associated simple
graph `bipGraph R`. Then `hub R` is at most the maximum degree of `bipGraph R`, including when
the graph has no edges.

Source: R. Chikhi, P. Medvedev, M. Milanič, S. Raskhodnikova, *On the readability of overlap
digraphs*, arXiv:1504.04616v1 (2015), Section 3.2, the paragraph after Lemma 3.4. -/
public theorem_wanted hub_le_maxDegree {S P : Type u} [Fintype S] [Fintype P]
    (R : S → P → Prop) [DecidableRel (bipGraph R).Adj] :
    hub R ≤ (bipGraph R).maxDegree

end MathlibExt.Combinatorics.Digraph.OverlapReadability
