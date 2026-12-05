/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.ComputationalBiology.TreeDiet

/-!
# Correctness of the tree-diet coloring dynamic program

Marchand, Ponty and Bulteau solve Tree-Diet by a three-color dynamic program over a rooted
tree-decomposition. The definitions are in `Domains.Biology.ComputationalBiology.TreeDiet`,
which also proves the counting bounds of Theorem 7;
`Domains.Biology.ComputationalBiology.TreeDietSeparation` proves the separation lemma (Lemma 1),
`Domains.Biology.ComputationalBiology.TreeDietColorings` the equivalence of tree-diets and
colorings (Proposition 1) and `Domains.Biology.ComputationalBiology.TreeDietRecurrence` the
recurrence for the cells (Theorem 6). This file states the remaining correctness result for a
rooted tree of bags `T` whose bags containing each vertex are connected:

* Theorem 7: when the root's bag is empty, the dynamic program evaluated at the root returns the
  number of edges minus the number of edges lost by a solution of Tree-Diet.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "FPT algorithm": Theorem 7.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TreeDietWanted

open Domains.Biology.ComputationalBiology.TreeDiet

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **The dynamic program solves Tree-Diet.** Let `T` be a rooted tree of bags whose bags
containing each vertex are connected and whose root bag is empty, let `G` be a graph on the
vertex type, let `T` have width `tw` and let `tw' < tw` be a target width. If `b` is a solution
of Tree-Diet for `G` with `d = tw - tw'`, then the dynamic program `dp` with target `tw'`,
evaluated at the root and the coloring of the empty root bag, equals the number of edges of `G`
minus the number of edges lost by `b`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Theorem 7 and its proof. -/
public theorem_wanted dp_root_eq_card_sub_card_lostEdges (T : RootedBagTree V)
    (hT : T.IsConnectedOccurrences) (h0 : T.bag 0 = ∅) (G : SimpleGraph V) [DecidableRel G.Adj]
    {tw tw' : ℕ} (hw : T.width = tw) (htw : tw' < tw) {b : Fin (T.n + 1) → Finset V}
    (hb : T.IsTreeDietSolution G (tw - tw') b) :
    T.dp G tw' 0 (fun _ => .red) =
      ((G.edgeFinset.card - ((T.withBags b).lostEdges G).card : ℕ) : WithBot ℕ)

end WantedExt.Biology.ComputationalBiology.TreeDietWanted
