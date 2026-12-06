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
which also proves the counting bounds of Theorem 7. This file states the four correctness
results for a rooted tree of bags `T` whose bags containing each vertex are connected:

* Proposition 1: the edge sets lost by `d`-tree-diets are exactly the edge sets left
  unrealizable by `d`-diet-valid colorings;
* Lemma 1: when the root's bag is empty, every realizable edge lies in exactly one set
  `count(C|P, C|X)` over the nodes `X ≠ 0` with parent `P`, and every bag in which both ends
  are green lies in the subtree of that `X`;
* Theorem 6: for a coloring `f` of the bag of `i` with at most `tw' + 1` green vertices, the
  table cell `c(Xᵢ, f)` equals the right-hand side of the recurrence on the table itself;
* Theorem 7: when the root's bag is empty, the dynamic program evaluated at the root returns the
  number of edges minus the number of edges lost by a solution of Tree-Diet.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "FPT algorithm": Proposition 1, Lemma 1, Theorems 6
and 7.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.TreeDietWanted

open Domains.Biology.ComputationalBiology.TreeDiet

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- **Tree-diets and diet-valid colorings lose the same edges.** Let `T` be a rooted tree of
bags whose bags containing each vertex are connected, let `G` be a graph on the vertex type, let
`d` be a natural number and let `L` be a set of edges. Some `d`-tree-diet of `T` loses exactly
the edges `L` of `G` if and only if some `d`-diet-valid coloring of `T` leaves exactly the edges
`L` of `G` unrealizable, that is, lost by its green tree.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Proposition 1 and its proof. -/
public theorem_wanted exists_isDTreeDiet_iff_exists_isDietValid (T : RootedBagTree V)
    (hT : T.IsConnectedOccurrences) (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (L : Finset (Sym2 V)) :
    (∃ b, T.IsDTreeDiet d b ∧ (T.withBags b).lostEdges G = L) ↔
      ∃ col, T.IsDietValid d col ∧ (T.greenTree col).lostEdges G = L

/-- **Separation lemma for realizable edges.** Let `T` be a rooted tree of bags whose bags
containing each vertex are connected and whose root bag is empty, let `G` be a graph on the
vertex type, let `col` be a valid coloring of `T` and let `e` be an edge of `G` realizable under
`col`. Then there is exactly one node `j ≠ 0` such that `e` lies in
`count G (restrict col (parent j)) (restrict col j)`, and every node whose bag has both ends of
`e` green lies in the subtree of that `j`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Lemma 1 and its proof. -/
public theorem_wanted existsUnique_mem_count (T : RootedBagTree V)
    (hT : T.IsConnectedOccurrences) (h0 : T.bag 0 = ∅) (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : Fin (T.n + 1) → V → Color) (hcol : T.IsValidColoring col) (e : Sym2 V)
    (he : e ∈ T.realizableEdges G col) :
    ∃ j, (j ≠ 0 ∧ e ∈ count G (T.restrict col (T.parent j)) (T.restrict col j)) ∧
      (∀ j', j' ≠ 0 ∧ e ∈ count G (T.restrict col (T.parent j')) (T.restrict col j') →
        j' = j) ∧
      ∀ k, e ∈ (T.greenBag col k).sym2 → k ∈ T.subtree j

/-- **Recurrence for the table cells.** Let `T` be a rooted tree of bags whose bags containing
each vertex are connected, let `G` be a graph on the vertex type, let `tw'` be a natural number,
let `i` be a node and let `f` be a coloring of the bag of `i` with at most `tw' + 1` green
vertices. Then the cell `c(Xᵢ, f)` equals the maximum, over the assignment maps `m` of the
orange vertices of `f`, of the sum over the children `j` of `i` of the maximum, over the
colorings `f'` of the bag of `j` compatible with `f` and `m`, of `c(Yⱼ, f')` plus the number of
edges in `count f f'`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Theorem 6 and its proof. -/
public theorem_wanted cell_eq_recurrence (T : RootedBagTree V)
    (hT : T.IsConnectedOccurrences) (G : SimpleGraph V) [DecidableRel G.Adj] (tw' : ℕ)
    (i : Fin (T.n + 1)) (f : V → Color) (hf : f ∈ bagColorings (T.bag i))
    (hg : (greens f).card ≤ tw' + 1) :
    T.cell G tw' i f = T.recurrence G (T.cell G tw') i f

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
