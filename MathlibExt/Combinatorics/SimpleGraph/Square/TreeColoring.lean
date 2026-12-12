/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Square
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

import Mathlib.Combinatorics.SimpleGraph.Copy

/-!
# Chromatic number of the square of a finite tree

A square coloring distinguishes a vertex from its neighbors and those neighbors from each
other. A closed neighborhood forces the palette size. In a tree this lower bound is attained.
-/

public section

namespace SimpleGraph

/-- **A closed neighborhood is a clique in the graph square.** A vertex and any one of
its neighbors are adjacent already. Two different neighbors are joined through the vertex
in two steps. This needs neither acyclicity nor finiteness.

Source: Frey, Lakhlef and Raynal, [distance-two coloring, p. 5](https://arxiv.org/pdf/1601.03225v1#page=6),
for the closed-neighborhood obstruction to using fewer colors. -/
theorem isClique_closedNeighborhood_square {V : Type*} (G : SimpleGraph V) (v : V) :
    G.square.IsClique (insert v (G.neighborSet v)) := by
  intro x hx y hy hxy
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact ⟨hxy, Or.inl ((Set.mem_insert_iff.mp hy).resolve_left hxy.symm)⟩
  rcases Set.mem_insert_iff.mp hy with rfl | hy
  · exact ⟨hxy, Or.inl (G.adj_symm hx)⟩
  · exact ⟨hxy, Or.inr ⟨v, G.adj_symm hx, hy⟩⟩

/-- **The graph square contains a clique of at least maximum degree plus one.** In a finite
nonempty simple graph, a maximum-degree vertex and all its neighbors form such a clique.
This lower bound does not require the graph to be a tree.

Source: Frey, Lakhlef and Raynal, [distance-two coloring, p. 5](https://arxiv.org/pdf/1601.03225v1#page=6),
for the maximum-degree lower bound. -/
theorem maxDegree_succ_le_square_cliqueNum {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.maxDegree + 1 ≤ G.square.cliqueNum := by
  classical
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  let C := insert v (G.neighborFinset v)
  have clique : G.square.IsClique (C : Set V) := by
    simpa only [C, Finset.coe_insert, coe_neighborFinset] using
      isClique_closedNeighborhood_square G v
  have card : C.card = G.maxDegree + 1 := by
    rw [hv, ← card_neighborFinset_eq_degree, Finset.card_insert_of_notMem]
    exact fun h => G.irrefl ((mem_neighborFinset ..).mp h)
  exact card ▸ clique.card_le_cliqueNum

variable {V : Type*} {G : SimpleGraph V}

/-- **Restoring a leaf preserves a square coloring.** Delete a leaf with unique neighbor `p`
from a simple graph and color the square of the remaining graph. Only the neighborhood
of `p` must be finite. If the palette has more colors than the original degree of `p`, that coloring
extends to the original square, with all surviving vertices retaining their colors.

Source: Frey, Lakhlef and Raynal, [Lemma 5, p. 11](https://arxiv.org/pdf/1601.03225v1#page=12),
for the constraint that a parent and its neighbors use different colors. The extension
from an arbitrary coloring after leaf deletion is proved here. -/
theorem Coloring.exists_extend_square_of_leaf {α : Type*} [Fintype α] {v p : V}
    [Fintype (G.neighborSet p)]
    (c : (G.induce {v}ᶜ).square.Coloring α) (hvp : G.Adj v p)
    (hleaf : ∀ w, G.Adj v w → w = p) (hk : G.degree p < Fintype.card α) :
    ∃ C : G.square.Coloring α, ∀ x : ({v}ᶜ : Set V), C x = c x := by
  classical
  -- Temporarily give the leaf its parent's color, so the open neighborhood of the parent
  -- already accounts for every forbidden color.
  let f (x : V) : α := if hx : x = v then c ⟨p, hvp.ne.symm⟩ else c ⟨x, hx⟩
  let used := (G.neighborFinset p).image f
  have hcard : used.card < Fintype.card α := Finset.card_image_le.trans_lt hk
  obtain ⟨a, ha⟩ : ∃ a, a ∉ used := by
    by_contra! h
    exact (used.card_lt_iff_ne_univ.mp hcard) (Finset.eq_univ_of_forall h)
  have fresh {y : V} (h : G.square.Adj v y) : a ≠ f y := by
    intro heq
    apply ha
    rw [heq]
    rcases h.2 with hvy | ⟨z, hvz, hzy⟩
    · have hy := hleaf y hvy
      subst y
      refine Finset.mem_image.mpr ⟨v, (G.mem_neighborFinset p v).mpr hvp.symm, ?_⟩
      simp [f, hvp.ne.symm]
    · obtain rfl := hleaf z hvz
      exact Finset.mem_image_of_mem f ((G.mem_neighborFinset _ _).mpr hzy)
  let g := Function.update f v a
  refine ⟨Coloring.mk g ?_, ?_⟩
  · intro x y h
    by_cases hx : x = v
    · subst x
      simpa [g, h.ne.symm] using fresh h
    by_cases hy : y = v
    · subst y
      simpa [g, h.ne] using (fresh h.symm).symm
    have hr : (G.induce {v}ᶜ).square.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      refine ⟨fun heq ↦ h.ne (congrArg Subtype.val heq), ?_⟩
      rcases h.2 with hxy | ⟨z, hxz, hzy⟩
      · exact Or.inl hxy
      · have hz : z ≠ v := by
          rintro rfl
          exact h.ne ((hleaf x hxz.symm).trans (hleaf y hzy).symm)
        exact Or.inr ⟨⟨z, hz⟩, hxz, hzy⟩
    simpa [g, f, hx, hy] using c.valid hr
  · intro x
    have hx : (x : V) ≠ v := x.property
    change g x = c x
    simp [g, f, hx]

/-- **A palette of maximum degree plus one colors a finite tree square.** There exists a
proper coloring with this palette, including when the tree consists of a single vertex.

Source: Frey, Lakhlef and Raynal, [Lemma 5, p. 11](https://arxiv.org/pdf/1601.03225v1#page=12),
for the sufficient palette size for distance-two coloring of a tree. -/
theorem IsTree.square_colorable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsTree) : G.square.Colorable (G.maxDegree + 1) := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl h => exact ⟨Coloring.mk (fun _ ↦ 0) fun {x y} hxy ↦ (hxy.ne (h.elim x y)).elim⟩
  | inr h =>
    obtain ⟨v, hv⟩ := hG.exists_vert_degree_one_of_nontrivial
    obtain ⟨p, hvp, hleaf⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    let H := G.induce {v}ᶜ
    have hH : H.IsTree :=
      ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hv, hG.isAcyclic.induce _⟩
    have hcol := IsTree.square_colorable hH
    have hle := (Copy.induce G ({v}ᶜ : Set V)).maxDegree_mono
    obtain ⟨c⟩ : H.square.Colorable (G.maxDegree + 1) := hcol.mono (Nat.add_le_add_right hle 1)
    obtain ⟨C, _⟩ := c.exists_extend_square_of_leaf hvp hleaf (by
      simpa using Nat.lt_succ_of_le (G.degree_le_maxDegree p))
    exact ⟨C⟩
termination_by Fintype.card V
decreasing_by
  classical
  exact Fintype.card_subtype_lt (x := v) (by simp)

/-- **The chromatic number of a tree square is one more than the original tree’s maximum degree.**
A proper coloring of the square distinguishes vertices at distances one and two. The tree
is nonempty by connectedness; for the one-vertex tree the formula gives one color.

Source: Frey, Lakhlef and Raynal, [pp. 5 and 11, Lemma 5](https://arxiv.org/pdf/1601.03225v1#page=12),
for the maximum-degree lower bound and its attainment for a tree. This is the chromatic
number statement, not a claim about a distributed protocol. -/
theorem IsTree.chromaticNumber_square {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) :
    T.square.chromaticNumber = (T.maxDegree + 1 : ℕ) := by
  let _ := hT.connected.nonempty
  have lower : ((T.maxDegree + 1 : ℕ) : ℕ∞) ≤ T.square.cliqueNum := by
    exact_mod_cast maxDegree_succ_le_square_cliqueNum T
  exact le_antisymm hT.square_colorable.chromaticNumber_le
    (lower.trans T.square.cliqueNum_le_chromaticNumber)

/-- **A tree square attains its chromatic number on a clique.** On a finite tree, the
largest clique in the square has size one more than the tree's maximum degree. In
particular the closed neighborhood of any vertex of maximum degree is a maximum clique.

Source: Frey, Lakhlef and Raynal, [distance-two coloring, p. 5](https://arxiv.org/pdf/1601.03225v1#page=6),
for the neighborhood lower bound. Equality with the clique number follows here from the
matching upper bound for colors. -/
theorem IsTree.cliqueNum_square {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) : T.square.cliqueNum = T.maxDegree + 1 := by
  let _ := hT.connected.nonempty
  apply le_antisymm _ (maxDegree_succ_le_square_cliqueNum T)
  have h := T.square.cliqueNum_le_chromaticNumber
  rw [hT.chromaticNumber_square] at h
  exact_mod_cast h

end SimpleGraph
