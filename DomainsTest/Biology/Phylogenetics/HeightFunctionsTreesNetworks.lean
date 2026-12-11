/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.HeightFunctionsTreesNetworks

/-! # Small networks for checking the pair-height and IP criteria -/

open Domains.Biology.Phylogenetics.TripNet Finset Relation

-- Definition 2 has no diagonal value, including when there is just one taxon.
example (h g : HeightFunction (Fin 1)) : h = g := by
  funext p
  have hle := Finset.card_le_one_of_subsingleton p.1
  have heq := p.2
  omega

-- A finite rooted DAG cannot realize an empty leaf set.
example {V : Type} [Fintype V] (G : Digraph V) (r : V) (acyclic : G.IsAcyclic)
    (rooted : ∀ v, ReflTransGen G.Adj r v) : ¬ ∀ v, ∃ w, G.Adj v w := by
  obtain ⟨v, sink, _⟩ := exists_leaf_max_depth acyclic rooted
  intro h
  obtain ⟨w,e⟩ := h v
  exact sink w e

private abbrev Vertex := Fin 7
private abbrev Rows := Array (List Vertex)
private def graph (parents : Rows) : Digraph Vertex := ⟨fun a b => a ∈ parents[b.val]!⟩
private def anc (rows : Rows) (a b : Vertex) : Prop := a ∈ rows[b.val]!
private instance (rows : Rows) : DecidableRel (anc rows) := fun a b =>
  inferInstanceAs (Decidable (a ∈ rows[b.val]!))
private instance (rows : Rows) : DecidableRel (graph rows).Adj := fun a b =>
  inferInstanceAs (Decidable (a ∈ rows[b.val]!))
private def level (rows : Array ℕ) (a : Vertex) := rows[a.val]!

-- Tables are checked against the actual edges: every positive-length path has a last edge.
private theorem reaches {P A : Rows} {g : Vertex → ℕ}
    (inc : ∀ a b, (graph P).Adj a b → g a < g b)
    (step : ∀ a b, anc A a b ↔ b = a ∨ ∃ c, anc A a c ∧ (graph P).Adj c b) (a b : Vertex) :
    ReflTransGen (graph P).Adj a b ↔ anc A a b := by
  induction b using (measure g).wf.induction with
  | h b ih =>
    rw [step, Relation.ReflTransGen.cases_tail_iff]
    apply or_congr_right
    intro _
    constructor <;> rintro ⟨c, hc, e⟩
    · exact ⟨c, (ih c (inc _ _ e)).mp hc, e⟩
    · exact ⟨c, (ih c (inc _ _ e)).mpr hc, e⟩

private def tableHeight (A : Rows) (g : Vertex → ℕ) (i j : Vertex) : ℕ :=
  univ.sup g - (univ.filter (fun c => anc A c i ∧ anc A c j)).sup g

private theorem actual_height {P A : Rows} {g : Vertex → ℕ} (zero : g 0 = 0)
    (inc : ∀ a b, (graph P).Adj a b → g a < g b)
    (par : ∀ v, v ≠ 0 → ∃ a, (graph P).Adj a v ∧ g v = g a + 1)
    (step : ∀ a b, anc A a b ↔ b = a ∨ ∃ c, anc A a c ∧ (graph P).Adj c b) (i j : Vertex) :
    height (graph P) 0 {i,j} = tableHeight A g i j := by
  have d := funext (rootDepth_eq_of_levels g zero inc par)
  have cs : commonAncestors (graph P) {i,j} = univ.filter (fun c => anc A c i ∧ anc A c j) := by
    ext c
    simp [commonAncestors, reaches inc step]
  rw [height, cs, d, tableHeight]

-- Figure 7: vertex 3 has parents 0 and 2. Removing 2 → 3 displays 45|6;
-- the deepest common ancestors in the original network have depths 1,1,2 respectively.
private def net : Rows := #[[],[0],[1],[0,2],[1],[2],[3]]
private def netAnc : Rows := #[[0],[0,1],[0,1,2],[0,1,2,3],[0,1,4],[0,1,2,5],[0,1,2,3,6]]
private def netLevel := level #[0,1,2,3,2,3,4]
private def kept : Rows := #[[],[0],[1],[0],[1],[2],[3]]
private def keptAnc : Rows := #[[0],[0,1],[0,1,2],[0,3],[0,1,4],[0,1,2,5],[0,3,6]]

private theorem net_height (i j : Vertex) : height (graph net) 0 {i,j} = tableHeight netAnc netLevel i j :=
  actual_height (by decide) (by decide) (by decide) (by decide) i j

example : Displays (graph net) 0 4 5 6 ∧ height (graph net) 0 {4,5} = 3 ∧
    height (graph net) 0 {4,6} = 3 ∧ height (graph net) 0 {5,6} = 2 := by
  have hr := reaches (P := kept) (A := keptAnc) (g := netLevel) (by decide) (by decide)
  have tr : (graph kept).IsRootedTree 0 := Digraph.isRootedTree_iff.mpr
    ⟨by decide, by decide, fun v => (hr 0 v).mpr ((by decide : ∀ w, anc keptAnc 0 w) v)⟩
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide,
    graph kept, by decide, tr, 1, (hr 1 4).mpr (by decide), (hr 1 5).mpr (by decide),
    fun h => (by decide : ¬ anc keptAnc 1 6) ((hr 1 6).mp h)⟩, ?_⟩
  simp only [net_height]
  decide

-- For ab|c and ac|d, BUILD splits d from abc, then c from ab, then a from b.
-- Compute the resulting tree's heights from its edges, not from the IP constraints.
private def tree : Rows := #[[],[0],[1],[2],[2],[1],[0]]
private def treeAnc : Rows := #[[0],[0,1],[0,1,2],[0,1,2,3],[0,1,2,4],[0,1,5],[0,6]]
private def treeLevel := level #[0,1,2,3,3,2,1]
private def pairs : Array (Vertex × Vertex) := #[(3,4),(3,5),(3,6),(4,5),(4,6),(5,6)]
private def treeValues (i : Fin 6) : ℕ :=
  tableHeight treeAnc treeLevel pairs[i.val]!.1 pairs[i.val]!.2
private def optimum (i : Fin 6) : ℕ := if i = 0 then 1 else if i = 1 then 2 else 3

example (i : Fin 6) : height (graph tree) 0 {pairs[i.val]!.1, pairs[i.val]!.2} = treeValues i :=
  actual_height (by decide) (by decide) (by decide) (by decide) _ _

-- ab, ac, ad, bc, bd, cd: the tree and the feasible competitor differ on bc alone.
private def feasibleFour (h : Fin 6 → ℕ) : Prop :=
  (∀ i, 1 ≤ h i ∧ h i ≤ 3) ∧ h 0 < h 1 ∧ h 0 < h 3 ∧ h 1 < h 2 ∧ h 1 < h 5

example : feasibleFour treeValues ∧ feasibleFour optimum ∧
    (∑ i, treeValues i) = 14 ∧ (∑ i, optimum i) = 15 := by
  unfold feasibleFour
  decide
