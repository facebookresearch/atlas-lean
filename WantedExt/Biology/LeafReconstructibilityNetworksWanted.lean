/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.LeafReconstructibilityNetworks

/-!
# Unknown-order leaf reconstruction of unrooted networks

In these targets the competitor is any phylogenetic network on the same labels, not necessarily
of the same order, degree sequence, level or decomposition type. The definition in §3 of the
cited paper requires equal vertex sets. Its arguments that recover the network from actual cards
motivate the versions below; we do not infer the stronger targets formally from the printed ones.
-/

@[expose] public section

namespace Phylogenetics.LeafDeck.Network

variable {X : Type} [Fintype X] [DecidableEq X] {n : ℕ}

/-- For a phylogenetic tree on at least five labels the entire leaf deck determines it against
all phylogenetic networks of unknown order. In particular the competitor is not assumed to be a
tree. The known-order version restricts these competitors to those with the same vertex count.
Hypothesis: The input is a phylogenetic tree.
Hypothesis: There are at least five labels.
Sources: van Iersel and Moulton, arXiv:1701.08982, Theorem 1 and its recognizability argument;
§3 literally specifies known order. -/
theorem_wanted tree_determined_by_deck (N : Network X n) (hT : N.IsPhylogeneticTree)
    (hX : 5 ≤ Fintype.card X) : N.Determines Finset.univ

/-- A decomposable phylogenetic network on at least five labelled leaves has a determining set
of at most two cards, even against phylogenetic competitors of unknown order. Decomposability
means some cut edge is internal. The known-order comparison permits fewer competitors.
Hypothesis: The input is a phylogenetic network.
Hypothesis: There is a nontrivial cut edge.
Hypothesis: There are at least five labels.
Sources: van Iersel and Moulton, arXiv:1701.08982, Theorem 2 and Corollary 6; this target uses
unknown order rather than the known-order convention printed in §3. -/
theorem_wanted decomposable_two_cards (N : Network X n) (hN : N.IsPhylogenetic)
    (hD : N.IsDecomposable) (hX : 5 ≤ Fintype.card X) : ∃ U : Finset X, U.card ≤ 2 ∧ N.Determines U

/-- A binary phylogenetic network of level at most four on at least five labelled leaves has
a determining set of at most two cards against phylogenetic competitors of unknown order. This
includes level one; unlike known-order reconstruction, no order is supplied to the comparison.
Hypothesis: The input is a phylogenetic network.
Hypothesis: Its internal vertices have degree three.
Hypothesis: Its level is at most four.
Hypothesis: There are at least five labels.
Sources: van Iersel and Moulton, arXiv:1701.08982, Theorem 4, including the level-one case
in its proof; §3 literally specifies known order. -/
theorem_wanted lowLevel_two_cards (N : Network X n) (hN : N.IsPhylogenetic)
    (hB : N.IsBinary) (hL : N.LevelAtMost 4) (hX : 5 ≤ Fintype.card X) :
    ∃ U : Finset X, U.card ≤ 2 ∧ N.Determines U

/-- A binary phylogenetic network on at least five labels and at least `6(|E|−|V|)+1` labels
is determined by its full deck among competitors of unknown order. The difference equals the
number of internal edges minus the number of internal vertices. The known-order comparison
is the restriction to competitors with that same vertex count.
Hypothesis: The input is a phylogenetic network.
Hypothesis: Every internal vertex has degree three.
Hypothesis: There are at least five labels.
Hypothesis: There are at least `6(|E|−|V|)+1` labels, with signed subtraction.
Sources: van Iersel and Moulton, SIAM J. Discrete Math. 32 (2018), Corollary 5.3 (maximum of
the two bounds); arXiv:1701.08982, Corollary 4 and proof. Unknown-order version of the target. -/
theorem_wanted binary_manyLeaves (N : Network X n) (hN : N.IsPhylogenetic) (hB : N.IsBinary)
    (hX : 5 ≤ Fintype.card X)
    (hE : 6 * (((N.edges.filter fun e => ¬ e.IsDiag).card : ℤ) - n) + 1 ≤ Fintype.card X) :
    N.Determines Finset.univ

end Phylogenetics.LeafDeck.Network
