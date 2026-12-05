/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The tree-diet problem and its coloring dynamic program

Marchand, Ponty and Bulteau reduce the width of a given tree-decomposition by deleting vertices
from its bags, while losing as few edges of the graph as possible. This file states their
problem, the three-color reformulation of its solutions and the table of their dynamic program.

A rooted tree of bags (`RootedBagTree`) has nodes `0, …, n`, root `0`, and a parent map that
decreases on every other node, so that every parent is numbered before its children. Its bags
are finite sets of vertices. The source's tree-decomposition of a graph `G` asks that the bags
containing each vertex induce a connected subtree and that every edge of `G` lie in a bag
(`IsTreeDecompositionOf`); a *tree-diet* deletes vertices from bags and keeps the first
condition (`IsTreeDiet`), and a `d`-tree-diet lowers the width by at least `d` (`IsDTreeDiet`).
The width is the largest bag size minus one, as an integer. The Tree-Diet problem asks for a
`d`-tree-diet losing the fewest edges (`IsTreeDietSolution`).

The coloring formulation colors every occurrence of a vertex green, orange or red under the
rules (R1)–(R4) (`IsValidColoring`); green occurrences are the kept ones, and an edge is
realizable when both its ends are green in a common bag (`realizableEdges`). The dynamic program
has a cell `cell i f` for each node `i` and coloring `f` of its bag, the largest number of edges
green together in a bag of the subtree of `i` but not in the bag of `i`; `recurrence` is the
right-hand side of the source's recurrence and `dp` evaluates it from the leaves to the root.

Proved here:

* `isDTreeDiet_iff`: for a tree of width `tw` and a target `tw' ≤ tw`, a `(tw - tw')`-tree-diet
  is a tree-diet all of whose bags have at most `tw' + 1` vertices;
* `isTreeDecompositionOf_deleteEdges`: a tree-diet is a tree-decomposition of the graph minus
  its lost edges;
* `card_visibleEdges_add_card_lostEdges`: visible and lost edges partition the edges;
* `dp_eq`: the algorithm `dp` satisfies the recurrence at every node;
* `card_bagColorings`, `card_compatible_le`, `card_orangeMaps_le`: the counting facts behind
  the source's time and space bounds;
* `dpCells_le` and `dpWork_le`: the table has at most `3 ^ (tw + 1) * (n + 1)` cells, and the
  recurrence enumerates at most `6 * Δ ^ (tw + 2) * 6 ^ tw * (n + 1)` combinations of a cell,
  an assignment map, a child and a compatible child coloring, for bags of at most `tw + 1`
  vertices and at most `Δ ≥ 1` children per node;
* `dpWork_le_of_binary`: with at most two children per node this is `24 * 12 ^ tw * (n + 1)`.

The separation lemma (Lemma 1) is proved in
`Domains.Biology.ComputationalBiology.TreeDietSeparation`, the equivalence of tree-diets and
colorings (Proposition 1) in `Domains.Biology.ComputationalBiology.TreeDietColorings`, and the
recurrence for the cells (Theorem 6) in `Domains.Biology.ComputationalBiology.TreeDietRecurrence`.
The correctness of the algorithm (Theorem 7) is stated in
`WantedExt.Biology.ComputationalBiology.TreeDietWanted`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, sections "Statement of the problem(s) and results" and "FPT
algorithm": Definition 1, Proposition 1, Lemma 1, Theorems 6 and 7, Corollary 1.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.TreeDiet

open Finset

/-- **Rooted tree of bags.** A finite rooted tree with nodes `0, …, n` and root `0`, given by a
parent map with `parent 0 = 0` (a Lean convention for the root) and `parent i < i` for every
node `i ≠ 0`, together with a finite bag `bag i` of vertices at every node.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Statement of the problem(s) and results" (trees of
bags) and section "FPT algorithm" (rooted tree-decompositions). -/
structure RootedBagTree (V : Type*) where
  /-- The largest node; the nodes are `0, …, n`. -/
  n : ℕ
  /-- The parent of each node. -/
  parent : Fin (n + 1) → Fin (n + 1)
  /-- The root is its own parent (a Lean convention). -/
  parent_zero : parent 0 = 0
  /-- The parent of a node other than the root has a smaller number. -/
  parent_lt : ∀ i, i ≠ 0 → parent i < i
  /-- The bag of each node. -/
  bag : Fin (n + 1) → Finset V

/-- **Colors of occurrences.** Green, orange and red, the three colors of the source's coloring
formulation.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Coloring formulation". -/
inductive Color where
  /-- Kept in the bag. -/
  | green
  /-- Removed from the bag, possibly kept further down. -/
  | orange
  /-- Removed from the bag and from its whole subtree. -/
  | red
  deriving DecidableEq

instance : Fintype Color :=
  ⟨{.green, .orange, .red}, fun x => by cases x <;> simp⟩

private theorem card_color : Fintype.card Color = 3 := rfl

section BagColorings

variable {V : Type*}

/-- **Coloring of one bag.** The colorings `f` of the vertices with `f v = red` for every
`v ∉ X` (a Lean convention: only the vertices of `X` carry a free color).

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Decomposition of the search space and
sub-problems". -/
def bagColorings [DecidableEq V] [Fintype V] (X : Finset V) : Finset (V → Color) :=
  Fintype.piFinset fun v => if v ∈ X then univ else {.red}

/-- **Green vertices of a bag coloring.** The vertices `v` with `f v = green`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Decomposition of the search space and sub-problems"
(the set `f⁻¹(g)`). -/
def greens [Fintype V] (f : V → Color) : Finset V :=
  univ.filter fun v => f v = .green

/-- **Edges counted at a child.** For a coloring `f` of a bag and a coloring `f'` of a child
bag, the edges of `G` whose two ends are green under `f'` but not both green under `f`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Theorem 6 and the proof of Lemma 1 (`count(f, h)`). -/
def count [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f f' : V → Color) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => e ∈ (greens f').sym2 ∧ e ∉ (greens f).sym2

private theorem prod_ite_mem_univ [Fintype V] [DecidableEq V] (X : Finset V) (a : ℕ) :
    ∏ u, (if u ∈ X then a else 1) = a ^ X.card := by
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- **Number of bag colorings.** A bag `X` has exactly `3 ^ |X|` colorings.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, proof of Theorem 7 ("a bag X may be colored in `3^|X|`
ways"). -/
theorem card_bagColorings [DecidableEq V] [Fintype V] (X : Finset V) :
    (bagColorings X).card = 3 ^ X.card := by
  rw [bagColorings, Fintype.card_piFinset, ← prod_ite_mem_univ X 3]
  refine Finset.prod_congr rfl fun u _ => ?_
  split_ifs
  · exact card_color
  · rfl

end BagColorings

namespace RootedBagTree

variable {V : Type*} (T : RootedBagTree V)

/-- **Same tree, new bags.** The rooted tree of bags with the parent map of `T` and the bag
`b i` at node `i`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Statement of the problem(s) and results". -/
def withBags (b : Fin (T.n + 1) → Finset V) : RootedBagTree V :=
  { T with bag := b }

/-- **Children of a node.** The nodes `j ≠ 0` with `parent j = i`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "FPT algorithm". -/
def children (i : Fin (T.n + 1)) : Finset (Fin (T.n + 1)) :=
  univ.filter fun j => j ≠ 0 ∧ T.parent j = i

/-- **Children containing a vertex.** The children `j` of the node `i` with `v ∈ bag j`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Definition 1 (R4) and Theorem 6. -/
def childrenWith [DecidableEq V] (i : Fin (T.n + 1)) (v : V) : Finset (Fin (T.n + 1)) :=
  (T.children i).filter fun j => v ∈ T.bag j

/-- **Subtree of a node.** The nodes `j` with `parent^[k] j = i` for some `k ≤ n` (given as
`k : Fin (n + 1)`), that is, the node `i` and its descendants.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Decomposition of the search space and sub-problems"
(the subtree `𝒯ᵢ` rooted at `Xᵢ`). -/
def subtree (i : Fin (T.n + 1)) : Finset (Fin (T.n + 1)) :=
  univ.filter fun j => ∃ k : Fin (T.n + 1), T.parent^[k.val] j = i

/-- **Connected occurrences.** For every vertex `v`, any two nodes whose bags contain `v` are
joined to a common ancestor by upward paths along which every bag contains `v`: there are
`k, l ≤ n` (as elements of `Fin (n + 1)`) with `parent^[k] i = parent^[l] j`,
`v ∈ bag (parent^[m] i)` for all `m ≤ k` and `v ∈ bag (parent^[m] j)` for all `m ≤ l`: the
bags containing `v` are connected, a walk in the tree being written as two upward paths.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Statement of the problem(s) and results". -/
def IsConnectedOccurrences : Prop :=
  ∀ v i j, v ∈ T.bag i → v ∈ T.bag j →
    ∃ k l : Fin (T.n + 1), T.parent^[k.val] i = T.parent^[l.val] j ∧
      (∀ m : Fin (T.n + 1), m ≤ k → v ∈ T.bag (T.parent^[m.val] i)) ∧
      ∀ m : Fin (T.n + 1), m ≤ l → v ∈ T.bag (T.parent^[m.val] j)

instance [DecidableEq V] [Fintype V] : Decidable T.IsConnectedOccurrences := by
  dsimp only [IsConnectedOccurrences]; infer_instance

/-- **Tree-decomposition of a graph.** The bags containing each vertex induce a connected
subtree (`IsConnectedOccurrences`), and both ends of every edge of `G` lie in a common bag, that
is, every edge is visible. As in the source, a vertex of `G` need not occur in any bag.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Statement of the problem(s) and results". -/
def IsTreeDecompositionOf (G : SimpleGraph V) : Prop :=
  T.IsConnectedOccurrences ∧ ∀ e ∈ G.edgeSet, ∃ i, e ∈ (T.bag i).sym2

instance [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Decidable (T.IsTreeDecompositionOf G) := by
  dsimp only [IsTreeDecompositionOf]; infer_instance

/-- **Visible edges.** The edges of `G` both of whose ends lie in a common bag.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Statement of the problem(s) and results". -/
def visibleEdges [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ∃ i, e ∈ (T.bag i).sym2

/-- **Lost edges.** The edges of `G` such that no bag contains both of their ends.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Statement of the problem(s) and results". -/
def lostEdges [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => ¬∃ i, e ∈ (T.bag i).sym2

/-- **Largest bag size.** The maximum of `(bag i).card` over all nodes `i`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Statement of the problem(s) and results". -/
def maxBagCard : ℕ :=
  univ.sup fun i => (T.bag i).card

/-- **Width.** The size of the largest bag minus one, `w(𝒯) = maxBagCard - 1`, as an integer
(so a tree whose bags are all empty has width `-1`).

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Statement of the problem(s) and results". -/
def width : ℤ :=
  (T.maxBagCard : ℤ) - 1

/-- **Tree-diet.** New bags `b i ⊆ bag i` on the same rooted tree such that the bags `b i`
containing each vertex still induce a connected subtree.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Statement of the problem(s) and results". -/
def IsTreeDiet (b : Fin (T.n + 1) → Finset V) : Prop :=
  (∀ i, b i ⊆ T.bag i) ∧ (T.withBags b).IsConnectedOccurrences

instance [DecidableEq V] [Fintype V] (b : Fin (T.n + 1) → Finset V) :
    Decidable (T.IsTreeDiet b) := by
  dsimp only [IsTreeDiet]; infer_instance

/-- **`d`-tree-diet.** A tree-diet `b` with `w(𝒯') ≤ w(𝒯) - d`, where `𝒯'` is the tree with the
bags `b`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Statement of the problem(s) and results". -/
def IsDTreeDiet (d : ℕ) (b : Fin (T.n + 1) → Finset V) : Prop :=
  T.IsTreeDiet b ∧ (T.withBags b).width ≤ T.width - d

instance [DecidableEq V] [Fintype V] (d : ℕ) (b : Fin (T.n + 1) → Finset V) :
    Decidable (T.IsDTreeDiet d b) := by
  dsimp only [IsDTreeDiet]; infer_instance

/-- **Solution of Tree-Diet.** A `d`-tree-diet `b` that loses at most as many edges of `G` as
every `d`-tree-diet. For a tree of width `tw` and a target `tw' < tw`, Tree-Diet asks for such a
`b` with `d = tw - tw'`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Statement of the problem(s) and results", problem
Tree-Diet. -/
def IsTreeDietSolution [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ) (b : Fin (T.n + 1) → Finset V) : Prop :=
  T.IsDTreeDiet d b ∧ ∀ b', T.IsDTreeDiet d b' →
    ((T.withBags b).lostEdges G).card ≤ ((T.withBags b').lostEdges G).card

/-- **Rule (R1).** At the node `j`, a vertex of the bag that is not in the parent's bag (or any
vertex of the root's bag) is green or orange.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Definition 1 (R1). -/
def RuleOne (col : Fin (T.n + 1) → V → Color) (j : Fin (T.n + 1)) : Prop :=
  ∀ v, v ∈ T.bag j → (j = 0 ∨ v ∉ T.bag (T.parent j)) → col j v = .green ∨ col j v = .orange

/-- **Rule (R2).** At a node `j ≠ 0`, a vertex of both bags that is green in the parent is green
or red in `j`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Definition 1 (R2). -/
def RuleTwo (col : Fin (T.n + 1) → V → Color) (j : Fin (T.n + 1)) : Prop :=
  j ≠ 0 → ∀ v, v ∈ T.bag j → v ∈ T.bag (T.parent j) → col (T.parent j) v = .green →
    col j v = .green ∨ col j v = .red

/-- **Rule (R3).** At a node `j ≠ 0`, a vertex of both bags that is red in the parent is red in
`j`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Definition 1 (R3). -/
def RuleThree (col : Fin (T.n + 1) → V → Color) (j : Fin (T.n + 1)) : Prop :=
  j ≠ 0 → ∀ v, v ∈ T.bag j → v ∈ T.bag (T.parent j) → col (T.parent j) v = .red →
    col j v = .red

/-- **Rule (R4).** At the node `i`, a vertex `v` of the bag that is orange is, when some child
contains `v`, not red in exactly one child `j` containing `v` and red in every other child
containing `v`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Definition 1 (R4). -/
def RuleFour [DecidableEq V] (col : Fin (T.n + 1) → V → Color) (i : Fin (T.n + 1)) : Prop :=
  ∀ v, v ∈ T.bag i → col i v = .orange → (∃ j, j ∈ T.childrenWith i v) →
    ∃ j, j ∈ T.childrenWith i v ∧ col j v ≠ .red ∧
      ∀ j', j' ∈ T.childrenWith i v → j' ≠ j → col j' v = .red

/-- **Valid coloring.** A color `col i v` for every node `i` and vertex `v` that obeys the rules
(R1)–(R4) at every node.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Definition 1. -/
def IsValidColoring [DecidableEq V] (col : Fin (T.n + 1) → V → Color) : Prop :=
  ∀ j, T.RuleOne col j ∧ T.RuleTwo col j ∧ T.RuleThree col j ∧ T.RuleFour col j

instance [DecidableEq V] (col : Fin (T.n + 1) → V → Color) (j : Fin (T.n + 1)) :
    Decidable (T.RuleOne col j) := by
  dsimp only [RuleOne]; infer_instance

instance [DecidableEq V] (col : Fin (T.n + 1) → V → Color) (j : Fin (T.n + 1)) :
    Decidable (T.RuleTwo col j) := by
  dsimp only [RuleTwo]; infer_instance

instance [DecidableEq V] (col : Fin (T.n + 1) → V → Color) (j : Fin (T.n + 1)) :
    Decidable (T.RuleThree col j) := by
  dsimp only [RuleThree]; infer_instance

instance [DecidableEq V] (col : Fin (T.n + 1) → V → Color) (j : Fin (T.n + 1)) :
    Decidable (T.RuleFour col j) := by
  dsimp only [RuleFour]; infer_instance

instance [DecidableEq V] (col : Fin (T.n + 1) → V → Color) :
    Decidable (T.IsValidColoring col) := by
  dsimp only [IsValidColoring]; infer_instance

/-- **Valid in a subtree.** The coloring `col` obeys (R1)–(R3) at every node of the subtree of
`i` other than `i`, and (R4) at every node of the subtree of `i`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Decomposition of the search space and sub-problems"
(the colorings `C(i, f)` of `𝒯ᵢ`). -/
def IsValidBelow [DecidableEq V] (col : Fin (T.n + 1) → V → Color) (i : Fin (T.n + 1)) :
    Prop :=
  ∀ j, j ∈ T.subtree i →
    (j ≠ i → T.RuleOne col j ∧ T.RuleTwo col j ∧ T.RuleThree col j) ∧ T.RuleFour col j

instance [DecidableEq V] [Fintype V] (col : Fin (T.n + 1) → V → Color) (i : Fin (T.n + 1)) :
    Decidable (T.IsValidBelow col i) := by
  dsimp only [IsValidBelow]; infer_instance

/-- **Green part of a bag.** The vertices `v ∈ bag i` with `col i v = green`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Coloring formulation". -/
def greenBag (col : Fin (T.n + 1) → V → Color) (i : Fin (T.n + 1)) : Finset V :=
  (T.bag i).filter fun v => col i v = .green

/-- **Green tree.** The tree of bags `greenBag col i`, obtained by deleting the orange and red
occurrences.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Coloring formulation". -/
def greenTree (col : Fin (T.n + 1) → V → Color) : RootedBagTree V :=
  T.withBags (T.greenBag col)

/-- **Realizable edges.** The edges of `G` whose two ends are green in a common bag.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Coloring formulation". -/
def realizableEdges [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : Fin (T.n + 1) → V → Color) : Finset (Sym2 V) :=
  (T.greenTree col).visibleEdges G

/-- **`d`-diet-valid coloring.** A valid coloring whose green tree has width at most
`w(𝒯) - d`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Coloring formulation" (before Proposition 1). -/
def IsDietValid [DecidableEq V] (d : ℕ) (col : Fin (T.n + 1) → V → Color) : Prop :=
  T.IsValidColoring col ∧ (T.greenTree col).width ≤ T.width - d

instance [DecidableEq V] [Fintype V] (d : ℕ) (col : Fin (T.n + 1) → V → Color) :
    Decidable (T.IsDietValid d col) := by
  dsimp only [IsDietValid]; infer_instance

/-- **Restriction to a bag.** The coloring `v ↦ col i v` of the bag `bag i`, with `red` outside
the bag.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Lemma 1 (the restrictions `C|P` and `C|X`). -/
def restrict [DecidableEq V] (col : Fin (T.n + 1) → V → Color) (i : Fin (T.n + 1)) :
    V → Color :=
  fun v => if v ∈ T.bag i then col i v else .red

/-- **Assignment maps for orange vertices.** For a coloring `f` of the bag of `i`, the maps `m`
sending each orange vertex `u ∈ bag i` that lies in some child to a child containing `u`, and
every other vertex to `i` (a Lean convention for the vertices that need no child).

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Theorem 6 (the maps `m`). -/
def orangeMaps [DecidableEq V] [Fintype V] (i : Fin (T.n + 1)) (f : V → Color) :
    Finset (V → Fin (T.n + 1)) :=
  Fintype.piFinset fun u =>
    if u ∈ T.bag i ∧ f u = .orange ∧ (T.childrenWith i u).Nonempty then T.childrenWith i u
    else {i}

/-- **Allowed colors at a child.** For a node `i`, its child `j`, a coloring `f` of the bag of
`i` and an assignment map `m`, the colors allowed for `u` in the bag of `j`:

* `{orange, green}` if `u ∈ bag j` and `u ∉ bag i`;
* `{green, red}` if `u ∈ bag j ∩ bag i` and `f u = green`;
* `{orange, green}` if `u ∈ bag j ∩ bag i`, `f u = orange` and `m u = j`;
* `{red}` in every other case, including `u ∉ bag j`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, proof of Theorem 7 (the enumeration of `f'_j(u)`). -/
def allowedColors [DecidableEq V] (i j : Fin (T.n + 1)) (f : V → Color)
    (m : V → Fin (T.n + 1)) (u : V) : Finset Color :=
  if u ∈ T.bag j then
    if u ∈ T.bag i then
      if f u = .green then {.green, .red}
      else if f u = .orange ∧ m u = j then {.orange, .green}
      else {.red}
    else {.orange, .green}
  else {.red}

/-- **Compatible child colorings.** The colorings `f'` of the bag of the child `j` with
`f' u ∈ allowedColors i j f m u` for every vertex `u`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Theorem 6 (`compatible(Yⱼ, f, m)`). -/
def compatible [DecidableEq V] [Fintype V] (i j : Fin (T.n + 1)) (f : V → Color)
    (m : V → Fin (T.n + 1)) : Finset (V → Color) :=
  Fintype.piFinset (T.allowedColors i j f m)

/-- **Right-hand side of the recurrence.** For a table `c` (with `⊥` playing `-∞`), the value
`max_m ∑_{j child of i} max_{f' compatible} (c j f' + |count f f'|)`, the maximum over the
assignment maps `m` and over the compatible colorings `f'` of each child `j`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Theorem 6. -/
def recurrence [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : Fin (T.n + 1) → (V → Color) → WithBot ℕ) (i : Fin (T.n + 1)) (f : V → Color) :
    WithBot ℕ :=
  (T.orangeMaps i f).sup fun m => ∑ j ∈ T.children i,
    (T.compatible i j f m).sup fun f' => c j f' + ((count G f f').card : WithBot ℕ)

/-- **Edges realizable inside a subtree but not at its root.** The edges of `G` whose two ends
are green in the bag of some node `j ≠ i` of the subtree of `i`, but not both green in the bag of
`i`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Decomposition of the search space and sub-problems"
(`RE↓(𝒯ᵢ, 𝒞, G)` in the proof of Theorem 6). -/
def belowEdges [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (col : Fin (T.n + 1) → V → Color) (i : Fin (T.n + 1)) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e =>
    (∃ j, j ∈ T.subtree i ∧ j ≠ i ∧ e ∈ (T.greenBag col j).sym2) ∧
      e ∉ (T.greenBag col i).sym2

/-- **Admissible colorings of a subtree.** The colorings `col` that agree with `f` on the bag of
`i`, are valid in the subtree of `i` and have at most `tw' + 1` green vertices in every bag of
that subtree.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Decomposition of the search space and sub-problems"
(the colorings `C(i, f)`). -/
def cellColorings [DecidableEq V] [Fintype V] (tw' : ℕ) (i : Fin (T.n + 1))
    (f : V → Color) : Finset (Fin (T.n + 1) → V → Color) :=
  univ.filter fun col => (∀ v ∈ T.bag i, col i v = f v) ∧ T.IsValidBelow col i ∧
    ∀ j, j ∈ T.subtree i → (T.greenBag col j).card ≤ tw' + 1

/-- **Table cell.** `c(Xᵢ, f)`: the largest number of edges in `belowEdges G col i` over the
admissible colorings `col` of the subtree of `i`, and `⊥` (for `-∞`) when there are none.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Decomposition of the search space and sub-problems"
(the table `c(Xᵢ, f)`). -/
def cell [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (tw' : ℕ) (i : Fin (T.n + 1)) (f : V → Color) : WithBot ℕ :=
  (T.cellColorings tw' i f).sup fun col => ((T.belowEdges G col i).card : WithBot ℕ)

/-- **The dynamic program.** `dp i f` is `⊥` when `f` has more than `tw' + 1` green vertices,
and otherwise the right-hand side of the recurrence with the values `dp j f'` at the children
`j` of `i`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Theorem 7 and its proof. -/
def dp [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (tw' : ℕ)
    (i : Fin (T.n + 1)) (f : V → Color) : WithBot ℕ :=
  if (greens f).card ≤ tw' + 1 then
    T.recurrence G (fun j f' => if i < j then dp G tw' j f' else ⊥) i f
  else ⊥
termination_by T.n + 1 - i.val
decreasing_by
  have := j.isLt
  have : i.val < j.val := by assumption
  omega

/-- **Table size.** `∑ᵢ |bagColorings (bag i)|`, the number of cells `(i, f)` of the table.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, proof of Theorem 7. -/
def dpCells [DecidableEq V] [Fintype V] : ℕ :=
  ∑ i, (bagColorings (T.bag i)).card

/-- **Work of the recurrence.** The number of combinations of a cell `(i, f)`, an assignment map
`m ∈ orangeMaps i f`, a child `j` of `i` and a coloring `f' ∈ compatible i j f m`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, proof of Theorem 7. -/
def dpWork [DecidableEq V] [Fintype V] : ℕ :=
  ∑ i, ∑ f ∈ bagColorings (T.bag i), ∑ m ∈ T.orangeMaps i f, ∑ j ∈ T.children i,
    (T.compatible i j f m).card

/-! ### Diets -/

/-- **Bag-size form of a diet.** For a rooted tree of bags `T` of width `tw` and a target
`tw' ≤ tw`, new bags `b` form a `(tw - tw')`-tree-diet of `T` exactly when they form a
tree-diet of `T` and every new bag has at most `tw' + 1` vertices.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Statement of the problem(s) and results". -/
theorem isDTreeDiet_iff {tw tw' : ℕ} (hw : T.width = tw) (htw : tw' ≤ tw)
    (b : Fin (T.n + 1) → Finset V) :
    T.IsDTreeDiet (tw - tw') b ↔ T.IsTreeDiet b ∧ ∀ i, (b i).card ≤ tw' + 1 := by
  unfold IsDTreeDiet
  rw [hw]
  have key : (T.withBags b).width ≤ (tw : ℤ) - ((tw - tw' : ℕ) : ℤ) ↔
      ∀ i, (b i).card ≤ tw' + 1 := by
    rw [Nat.cast_sub htw]
    unfold width maxBagCard
    change ((univ.sup fun i => (b i).card : ℕ) : ℤ) - 1 ≤ _ ↔ _
    have : ((univ.sup fun i => (b i).card : ℕ) : ℤ) - 1 ≤ (tw : ℤ) - ((tw : ℤ) - tw') ↔
        (univ.sup fun i => (b i).card) ≤ tw' + 1 := by omega
    rw [this, Finset.sup_le_iff]
    simp
  rw [key]

/-- **A diet decomposes the graph minus its lost edges.** If new bags `b` form a tree-diet of a
rooted tree of bags `T`, then the tree with the bags `b` is a tree-decomposition of the graph
`G` with the edges lost by `b` deleted.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Statement of the problem(s) and results". -/
theorem isTreeDecompositionOf_deleteEdges [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {b : Fin (T.n + 1) → Finset V} (hb : T.IsTreeDiet b) :
    (T.withBags b).IsTreeDecompositionOf
      (G.deleteEdges ((T.withBags b).lostEdges G : Set (Sym2 V))) := by
  refine ⟨hb.2, fun e he => ?_⟩
  rw [SimpleGraph.edgeSet_deleteEdges] at he
  obtain ⟨heG, hel⟩ := he
  by_contra hne
  apply hel
  simp only [lostEdges, coe_filter, SimpleGraph.mem_edgeFinset, Set.mem_ofPred_eq]
  exact ⟨heG, hne⟩

/-- **Visible and lost edges partition the edges.** For every rooted tree of bags `T` and graph
`G` on a finite vertex type, the numbers of visible and of lost edges of `G` add up to the
number of edges of `G`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Statement of the problem(s) and results". -/
theorem card_visibleEdges_add_card_lostEdges [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (T.visibleEdges G).card + (T.lostEdges G).card = G.edgeFinset.card :=
  Finset.card_filter_add_card_filter_not _

/-! ### The dynamic program -/

theorem lt_of_mem_children {i j : Fin (T.n + 1)} (hj : j ∈ T.children i) : i < j := by
  simp only [children, mem_filter, mem_univ, true_and] at hj
  obtain ⟨hj0, rfl⟩ := hj
  exact T.parent_lt j hj0

private theorem recurrence_congr [DecidableEq V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {c c' : Fin (T.n + 1) → (V → Color) → WithBot ℕ} (i : Fin (T.n + 1))
    (f : V → Color) (h : ∀ j ∈ T.children i, ∀ f', c j f' = c' j f') :
    T.recurrence G c i f = T.recurrence G c' i f := by
  unfold recurrence
  refine Finset.sup_congr rfl fun m _ => Finset.sum_congr rfl fun j hj => ?_
  exact Finset.sup_congr rfl fun f' _ => by rw [h j hj f']

/-- **The algorithm evaluates the recurrence.** For every node `i` and coloring `f`, `dp i f` is
`⊥` when `f` has more than `tw' + 1` green vertices, and otherwise equals the right-hand side of
the recurrence of Theorem 6 evaluated on the table `dp` itself.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Theorems 6 and 7. -/
theorem dp_eq [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (tw' : ℕ)
    (i : Fin (T.n + 1)) (f : V → Color) :
    T.dp G tw' i f =
      if (greens f).card ≤ tw' + 1 then T.recurrence G (T.dp G tw') i f else ⊥ := by
  rw [dp]
  split_ifs
  · exact T.recurrence_congr G i f fun j hj f' => by simp [T.lt_of_mem_children hj]
  · rfl

/-- **Membership in the admissible colorings.** A coloring `col` is admissible for the node `i`,
the coloring `f` and the target `tw'` exactly when it agrees with `f` on the bag of `i`, is valid
in the subtree of `i` and has at most `tw' + 1` green vertices in every bag of that subtree.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "Decomposition of the search space and sub-problems"
(the colorings `C(i, f)`). -/
theorem mem_cellColorings [DecidableEq V] [Fintype V] {tw' : ℕ} {i : Fin (T.n + 1)}
    {f : V → Color} {col : Fin (T.n + 1) → V → Color} :
    col ∈ T.cellColorings tw' i f ↔ (∀ v ∈ T.bag i, col i v = f v) ∧ T.IsValidBelow col i ∧
      ∀ j, j ∈ T.subtree i → (T.greenBag col j).card ≤ tw' + 1 := by
  simp [cellColorings]

/-! ### Counting -/

/-- **Number of compatible child colorings.** For every node `i`, child `j`, coloring `f`
and assignment map `m`, there are at most `2 ^ |bag j|` compatible colorings of the bag of `j`.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, proof of Theorem 7 ("2 possibilities ... of color for each
vertex in a child"). -/
theorem card_compatible_le [DecidableEq V] [Fintype V] (i j : Fin (T.n + 1)) (f : V → Color)
    (m : V → Fin (T.n + 1)) : (T.compatible i j f m).card ≤ 2 ^ (T.bag j).card := by
  rw [compatible, Fintype.card_piFinset, ← prod_ite_mem_univ (T.bag j) 2]
  refine Finset.prod_le_prod fun u _ => ?_
  unfold allowedColors
  split_ifs <;> decide

/-- **Number of assignment maps.** If every node has at most `Δ` children and `1 ≤ Δ`, then a
coloring `f` of the bag of `i` has at most `Δ ^ |bag i|` assignment maps.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, proof of Theorem 7 ("`O(Δ^{tw+1})` possibilities for m"). -/
theorem card_orangeMaps_le [DecidableEq V] [Fintype V] {Δ : ℕ} (hΔ : 1 ≤ Δ)
    (hch : ∀ i, (T.children i).card ≤ Δ) (i : Fin (T.n + 1)) (f : V → Color) :
    (T.orangeMaps i f).card ≤ Δ ^ (T.bag i).card := by
  rw [orangeMaps, Fintype.card_piFinset, ← prod_ite_mem_univ (T.bag i) Δ]
  refine Finset.prod_le_prod fun u _ => ?_
  split_ifs with h h'
  · exact (Finset.card_filter_le _ _).trans (hch i)
  · exact absurd h.1 h'
  · simpa using hΔ
  · simp

/-- **Space bound.** If every bag has at most `tw + 1` vertices, the table has at most
`3 ^ (tw + 1) * (n + 1)` cells.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Theorem 7 (space `O(3^{tw} · n)`) and its proof. -/
theorem dpCells_le [DecidableEq V] [Fintype V] {tw : ℕ} (hbag : ∀ i, (T.bag i).card ≤ tw + 1) :
    T.dpCells ≤ 3 ^ (tw + 1) * (T.n + 1) := by
  unfold dpCells
  calc ∑ i, (bagColorings (T.bag i)).card ≤ ∑ _i : Fin (T.n + 1), 3 ^ (tw + 1) :=
        Finset.sum_le_sum fun i _ => by
          rw [card_bagColorings]; exact Nat.pow_le_pow_right (by omega) (hbag i)
    _ = 3 ^ (tw + 1) * (T.n + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **Time bound.** If every bag has at most `tw + 1` vertices and every node has at most `Δ`
children, with `1 ≤ Δ`, then the recurrence enumerates at most
`6 * Δ ^ (tw + 2) * 6 ^ tw * (n + 1)` combinations of a cell, an assignment map, a child and a
compatible child coloring.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Theorem 7 (time `O(Δ^{tw+2} · 6^{tw} · n)`) and its proof. -/
theorem dpWork_le [DecidableEq V] [Fintype V] {tw Δ : ℕ} (hbag : ∀ i, (T.bag i).card ≤ tw + 1)
    (hΔ : 1 ≤ Δ) (hch : ∀ i, (T.children i).card ≤ Δ) :
    T.dpWork ≤ 6 * Δ ^ (tw + 2) * 6 ^ tw * (T.n + 1) := by
  have hc : ∀ i j f m, (T.compatible i j f m).card ≤ 2 ^ (tw + 1) := fun i j f m =>
    (T.card_compatible_le i j f m).trans (Nat.pow_le_pow_right (by omega) (hbag j))
  have hm : ∀ i f, (T.orangeMaps i f).card ≤ Δ ^ (tw + 1) := fun i f =>
    (T.card_orangeMaps_le hΔ hch i f).trans (Nat.pow_le_pow_right hΔ (hbag i))
  have hf : ∀ i, (bagColorings (T.bag i)).card ≤ 3 ^ (tw + 1) := fun i => by
    rw [card_bagColorings]; exact Nat.pow_le_pow_right (by omega) (hbag i)
  unfold dpWork
  calc ∑ i, ∑ f ∈ bagColorings (T.bag i), ∑ m ∈ T.orangeMaps i f, ∑ j ∈ T.children i,
        (T.compatible i j f m).card
      ≤ ∑ _i : Fin (T.n + 1), 3 ^ (tw + 1) * (Δ ^ (tw + 1) * (Δ * 2 ^ (tw + 1))) := by
        refine Finset.sum_le_sum fun i _ => ?_
        calc ∑ f ∈ bagColorings (T.bag i), ∑ m ∈ T.orangeMaps i f, ∑ j ∈ T.children i,
              (T.compatible i j f m).card
            ≤ ∑ _f ∈ bagColorings (T.bag i), Δ ^ (tw + 1) * (Δ * 2 ^ (tw + 1)) := by
              refine Finset.sum_le_sum fun f _ => ?_
              calc ∑ m ∈ T.orangeMaps i f, ∑ j ∈ T.children i, (T.compatible i j f m).card
                  ≤ ∑ _m ∈ T.orangeMaps i f, Δ * 2 ^ (tw + 1) := by
                    refine Finset.sum_le_sum fun m _ => ?_
                    calc ∑ j ∈ T.children i, (T.compatible i j f m).card
                        ≤ ∑ _j ∈ T.children i, 2 ^ (tw + 1) :=
                          Finset.sum_le_sum fun j _ => hc i j f m
                      _ = (T.children i).card * 2 ^ (tw + 1) := by simp
                      _ ≤ Δ * 2 ^ (tw + 1) := Nat.mul_le_mul_right _ (hch i)
                _ = (T.orangeMaps i f).card * (Δ * 2 ^ (tw + 1)) := by simp
                _ ≤ Δ ^ (tw + 1) * (Δ * 2 ^ (tw + 1)) := Nat.mul_le_mul_right _ (hm i f)
          _ = (bagColorings (T.bag i)).card * (Δ ^ (tw + 1) * (Δ * 2 ^ (tw + 1))) := by simp
          _ ≤ 3 ^ (tw + 1) * (Δ ^ (tw + 1) * (Δ * 2 ^ (tw + 1))) :=
              Nat.mul_le_mul_right _ (hf i)
    _ = 6 * Δ ^ (tw + 2) * 6 ^ tw * (T.n + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          show (6 : ℕ) ^ tw = 2 ^ tw * 3 ^ tw by rw [← mul_pow]; norm_num]
        ring

/-- **Binary tree-decompositions.** If every bag has at most `tw + 1` vertices and every node has
at most two children, the recurrence enumerates at most `24 * 12 ^ tw * (n + 1)` combinations,
an `O(12^{tw} n)` count.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "For general tree-decompositions" (the `O(12^{tw} n)`
time on binary tree-decompositions) and Corollary 1. -/
theorem dpWork_le_of_binary [DecidableEq V] [Fintype V] {tw : ℕ}
    (hbag : ∀ i, (T.bag i).card ≤ tw + 1) (hch : ∀ i, (T.children i).card ≤ 2) :
    T.dpWork ≤ 24 * 12 ^ tw * (T.n + 1) := by
  refine (T.dpWork_le hbag (by norm_num) hch).trans_eq ?_
  rw [show (12 : ℕ) ^ tw = 2 ^ tw * 6 ^ tw by rw [← mul_pow]; norm_num]
  ring

end RootedBagTree

end Domains.Biology.ComputationalBiology.TreeDiet
