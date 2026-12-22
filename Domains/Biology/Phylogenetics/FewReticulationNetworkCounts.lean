/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.FiniteDAG
public import MathlibExt.GroupTheory.InducedPermutations
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

/-! # Leaf labelings of binary phylogenetic networks

The appendix labeling formula of Fuchs, Gittenberger and Mansouri concerns general
networks. Its counterexample below is not tree-child: two reticulations directly precede
a third. It does not contradict their enumeration theorems for tree-child or normal networks.
-/

@[expose] public section

namespace PhylogeneticNetwork

/-- For a finite simple digraph with decidable adjacency, the pair of numbers of parents
and children of a vertex, in that order.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 258,
https://ajc.maths.uq.edu.au/v81.p257. -/
def degrees {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (v : V) : ℕ × ℕ :=
  ((G.parentsOf v).card, (Finset.univ.filter (fun w => G.Adj v w)).card)

/-- A finite simple digraph with decidable adjacency is a binary network at `r` if it is
acyclic, every vertex is reachable from `r`, `r` has degrees `(0,2)`, and each other vertex
has degrees `(1,0)`, `(1,2)` or `(2,1)` (leaf, tree vertex or reticulation).

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 258,
https://ajc.maths.uq.edu.au/v81.p257. -/
def BinaryAt {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (r : V) : Prop :=
  G.IsAcyclic ∧ (∀ v, Relation.ReflTransGen G.Adj r v) ∧ degrees G r = (0, 2) ∧
    ∀ v, v ≠ r → degrees G v ∈ ([(1, 0), (1, 2), (2, 1)] : List (ℕ × ℕ))

/-- For a finite simple digraph with decidable adjacency and a designated root `r`, a
candidate site is the root singleton, or one or two tree vertices (degrees `(1,2)`) such
that every edge entering their combined descendant set ends at one of those vertices.
Descendants include the vertices themselves. Repeating a vertex encodes a singleton. This
is the necessary entrance condition only: neither symmetry nor independence is imposed.

Sources: Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81 (2021), p. 281,
https://ajc.maths.uq.edu.au/v81.p257, definitions before Theorem A.1. -/
def EntranceSite {V : Type*} [Fintype V] [DecidableEq V] (G : Digraph V)
    [DecidableRel G.Adj] (r : V) (s : Finset V) : Prop :=
  s = {r} ∨ ∃ u v, degrees G u = (1, 2) ∧ degrees G v = (1, 2) ∧ s = {u, v} ∧
    ∀ a b, G.Adj a b → (Relation.ReflTransGen G.Adj u b ∨ Relation.ReflTransGen G.Adj v b) →
      (Relation.ReflTransGen G.Adj u a ∨ Relation.ReflTransGen G.Adj v a) ∨ b = u ∨ b = v

/-- The ordered child lists on the fifteen vertices of the counterexample: `0` branches
into `1,2`, each branches into two tree vertices, and the latter each have a pendant leaf
and one child leading to the common reticulation `9` and leaf `14`. The full incidence
list is given below; the child order is not part of the digraph.

Sources: construction here for Appendix A of Fuchs, Gittenberger and Mansouri,
Australas. J. Combin. 81 (2021), https://ajc.maths.uq.edu.au/v81.p257. -/
def fiveLeafChildren : Fin 15 → List (Fin 15) :=
  ![[1, 2], [3, 4], [5, 6], [7, 10], [7, 11], [8, 12], [8, 13], [9], [9], [14],
    [], [], [], [], []]

/-- The simple digraph on `0,…,14` in which `0` has children `1,2`, these have children
`3,4` and `5,6`, respectively, and `3,…,6` each have their own leaf `10,…,13`.
The second edges out of `3,4` meet at `7`, those out of `5,6` meet at `8`, and the paths
from `7` and `8` meet at `9`, whose child is leaf `14`.

Sources: constructed here to test Theorem A.1 of Fuchs, Gittenberger and Mansouri,
Australas. J. Combin. 81 (2021), p. 281, https://ajc.maths.uq.edu.au/v81.p257. -/
def fiveLeafNetwork : Digraph (Fin 15) := Digraph.mk' fun u v => (fiveLeafChildren u).contains v

/-- Adjacency of the displayed fifteen-vertex network is decidable by membership in its
explicit child list.

Sources: construction here for Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81
(2021), Appendix A, https://ajc.maths.uq.edu.au/v81.p257. -/
instance fiveLeafAdjDecidable : DecidableRel fiveLeafNetwork.Adj :=
  inferInstanceAs (DecidableRel (Digraph.mk' _).Adj)

/-- In the fifteen-vertex network `fiveLeafNetwork`, leaf position `i = 0,…,4` names
vertex `10+i`. A bijection of these five positions with five labels is a leaf labeling.

Sources: construction here for Fuchs, Gittenberger and Mansouri, Australas. J. Combin. 81
(2021), p. 281, Theorem A.1, https://ajc.maths.uq.edu.au/v81.p257. -/
def fiveLeaves (i : Fin 5) : Fin 15 := ⟨10 + i.val, by omega⟩

private def descendants : Fin 15 → List (Fin 15) :=
  ![[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14], [1,3,4,7,9,10,11,14], [2,5,6,8,9,12,13,14],
    [3,7,9,10,14], [4,7,9,11,14], [5,8,9,12,14], [6,8,9,13,14], [7,9,14], [8,9,14],
    [9,14], [10], [11], [12], [13], [14]]

private theorem edge_increases :
    ∀ u v : Fin 15, fiveLeafNetwork.Adj u v → u.val < v.val := by decide

private theorem reach_of_mem (u v : Fin 15) (h : v ∈ descendants u) :
    Relation.ReflTransGen fiveLeafNetwork.Adj u v := by
  have step : ∀ a b : Fin 15, b ∈ descendants a → a = b ∨
      ∃ c, fiveLeafNetwork.Adj a c ∧ b ∈ descendants c := by decide
  rcases step u v h with rfl | ⟨c, hc, hc'⟩
  · exact .refl
  · exact (Relation.ReflTransGen.single hc).trans (reach_of_mem c v hc')
termination_by 15 - u.val
decreasing_by have := edge_increases u c hc; have := c.isLt; omega

private theorem mem_of_reach {u v : Fin 15} (h : Relation.ReflTransGen fiveLeafNetwork.Adj u v) :
    v ∈ descendants u := by
  have closed : ∀ a b c : Fin 15, b ∈ descendants a → fiveLeafNetwork.Adj b c →
      c ∈ descendants a := by decide
  induction h with
  | refl => exact (by decide : ∀ a : Fin 15, a ∈ descendants a) _
  | tail _ e ih => exact closed _ _ _ ih e

private theorem example_binary : BinaryAt fiveLeafNetwork 0 := by
  refine ⟨?_, fun v => reach_of_mem 0 v ((by decide : ∀ w : Fin 15, w ∈ descendants 0) v),
    by decide, by decide⟩
  intro v cycle
  have inc {x y : Fin 15} (h : Relation.TransGen fiveLeafNetwork.Adj x y) : x.val < y.val := by
    induction h with
    | single e => exact edge_increases _ _ e
    | tail _ e ih => exact ih.trans (edge_increases _ _ e)
  exact Nat.lt_irrefl _ (inc cycle)

private def closedAt (i j : Fin 15) : Bool :=
  decide (∀ a b, fiveLeafNetwork.Adj a b → (b ∈ descendants i ∨ b ∈ descendants j) →
    (a ∈ descendants i ∨ a ∈ descendants j) ∨ b = i ∨ b = j)

private theorem entrance_subset {s : Finset (Fin 15)} (h : EntranceSite fiveLeafNetwork 0 s) :
    s ∈ ({{0}, {1, 2}} : Finset (Finset (Fin 15))) := by
  rcases h with rfl | ⟨u, v, hu, hv, rfl, h⟩
  · simp
  have certificate : ∀ i j : Fin 15, degrees fiveLeafNetwork i = (1, 2) →
      degrees fiveLeafNetwork j = (1, 2) → closedAt i j = true →
      ({i,j} : Finset (Fin 15)) ∈ ({{0}, {1, 2}} : Finset (Finset (Fin 15))) := by decide
  apply certificate u v hu hv
  apply decide_eq_true
  intro a b hab hb
  exact (h a b hab (hb.imp (reach_of_mem u b) (reach_of_mem v b))).imp
    (fun ha => ha.imp mem_of_reach mem_of_reach) id

private def paired (p : Equiv.Perm (Fin 5)) : Prop :=
  ∀ i j : Fin 5, i.val / 2 = j.val / 2 → (p i).val / 2 = (p j).val / 2

private instance (p : Equiv.Perm (Fin 5)) : Decidable (paired p) :=
  inferInstanceAs (Decidable (∀ i j : Fin 5, i.val / 2 = j.val / 2 →
    (p i).val / 2 = (p j).val / 2))

private def grandparent (u w : Fin 15) : Prop :=
  ∃ v, fiveLeafNetwork.Adj u v ∧ fiveLeafNetwork.Adj v w

private instance (u w : Fin 15) : Decidable (grandparent u w) :=
  inferInstanceAs (Decidable (∃ v, fiveLeafNetwork.Adj u v ∧ fiveLeafNetwork.Adj v w))

private theorem shared_grandparent : ∀ i j : Fin 5, i.val / 2 = j.val / 2 ↔
    ∃ u, grandparent u (fiveLeaves i) ∧ grandparent u (fiveLeaves j) := by decide

private theorem paired_of_induced {p : Equiv.Perm (Fin 5)}
    (hp : p ∈ Equiv.Perm.inducedOn fiveLeafNetwork.Adj fiveLeaves) : paired p := by
  obtain ⟨g, hg, hi⟩ := hp
  intro i j h
  obtain ⟨u, ⟨a, hua, hai⟩, ⟨b, hub, hbj⟩⟩ := (shared_grandparent i j).1 h
  apply (shared_grandparent (p i) (p j)).2
  rw [← hi i, ← hi j]
  exact ⟨g u, ⟨g a, (hg _ _).2 hua, (hg _ _).2 hai⟩,
    ⟨g b, (hg _ _).2 hub, (hg _ _).2 hbj⟩⟩

private def swapSides : Equiv.Perm (Fin 15) :=
  Equiv.swap 1 2 * Equiv.swap 3 5 * Equiv.swap 4 6 * Equiv.swap 7 8 *
    Equiv.swap 10 12 * Equiv.swap 11 13

private def swapLeft : Equiv.Perm (Fin 15) := Equiv.swap 3 4 * Equiv.swap 10 11
private def swapRight : Equiv.Perm (Fin 15) := Equiv.swap 5 6 * Equiv.swap 12 13

private def lifts (s : Fin 8) : Equiv.Perm (Fin 15) :=
  (if s.val / 4 = 0 then 1 else swapSides) *
    (if s.val / 2 % 2 = 0 then 1 else swapLeft) * (if s.val % 2 = 0 then 1 else swapRight)

private theorem lift_preserves : ∀ s a b,
    fiveLeafNetwork.Adj (lifts s a) (lifts s b) ↔ fiveLeafNetwork.Adj a b := by decide

local instance : Fintype (Equiv.Perm (Fin 5)) := fintypePerm

set_option maxRecDepth 4096 in
private theorem induced_iff (p : Equiv.Perm (Fin 5)) :
    p ∈ Equiv.Perm.inducedOn fiveLeafNetwork.Adj fiveLeaves ↔ paired p := by
  refine ⟨paired_of_induced, fun h => ?_⟩
  have exhaust : ∀ q : Equiv.Perm (Fin 5), paired q →
      ∃ s : Fin 8, ∀ i, lifts s (fiveLeaves i) = fiveLeaves (q i) := by decide
  obtain ⟨s, hs⟩ := exhaust p h
  exact ⟨lifts s, lift_preserves s, hs⟩

set_option maxRecDepth 4096 in
private theorem card_induced :
    Nat.card (Equiv.Perm.inducedOn fiveLeafNetwork.Adj fiveLeaves) = 8 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight induced_iff), Nat.card_eq_fintype_card]
  decide

/-- **Five leaves, three reticulations, and fifteen distinct leaf labelings.** The specified
simple digraph is binary at vertex `0`, has three vertices of indegree two, and `fiveLeaves`
identifies precisely its five leaves without repetition. Up to directed graph isomorphism,
its labelings are the cosets of the group induced on those positions; there are fifteen.
For every collection of sites satisfying the appendix's necessary entrance condition, its
size `f` is at most two and `5! / 2^f ≥ 30` in the rationals. This includes the collection of
all independent sites, regardless of the subsequent symmetry test. Thus the count is not
`5! / 2^f` for that collection. This is a general network, not a tree-child network.

Sources: counterexample derived here to Fuchs, Gittenberger and Mansouri, Australas.
J. Combin. 81 (2021), pp. 280–281, Theorem A.1, https://ajc.maths.uq.edu.au/v81.p257. -/
theorem fiveLeaf_labelling_counterexample :
    BinaryAt fiveLeafNetwork 0 ∧
    (Finset.univ.filter (fun v => (degrees fiveLeafNetwork v).1 = 2)).card = 3 ∧
    Function.Injective fiveLeaves ∧
    (∀ v, (∃ i, fiveLeaves i = v) ↔ degrees fiveLeafNetwork v = (1, 0)) ∧
    Nat.card ((Equiv.Perm (Fin 5)) ⧸ Equiv.Perm.inducedOn fiveLeafNetwork.Adj fiveLeaves) = 15 ∧
    ∀ sites : Finset (Finset (Fin 15)), (∀ s ∈ sites, EntranceSite fiveLeafNetwork 0 s) →
      sites.card ≤ 2 ∧ (30 : ℚ) ≤ (Nat.factorial 5 : ℚ) / 2 ^ sites.card := by
  refine ⟨example_binary, by decide, ?_, by decide, ?_, ?_⟩
  · intro i j h
    exact Fin.ext (by simpa [fiveLeaves] using congrArg Fin.val h)
  · have h := Equiv.Perm.card_labellings_mul_card_inducedOn fiveLeafNetwork.Adj fiveLeaves
    rw [card_induced] at h
    norm_num [Nat.factorial] at h
    omega
  · intro sites hs
    have h := Finset.card_le_card (fun s h => entrance_subset (hs s h))
    have bound : sites.card ≤ 2 := h.trans_eq (by decide)
    refine ⟨bound, ?_⟩
    generalize hcard : sites.card = f at *
    interval_cases f <;> norm_num [Nat.factorial]

end PhylogeneticNetwork
