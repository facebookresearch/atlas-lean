/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Minimum degree, paths and cycles

Every finite simple graph with an edge has a subgraph $H$ with
$\delta(H)>\varepsilon(H)\ge\varepsilon(G)$, where $\varepsilon$ counts edges per vertex.
Every finite nonempty simple graph has a path of length $\delta(G)$ and, if $\delta(G)\ge 2$,
a cycle of length at least $\delta(G)+1$.
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W]

/-- **Number of edges per vertex.** For a finite simple graph $G=(V,E)$, the ratio
$\varepsilon(G)$ is $|E|/|V|$, with value $0$ when $V$ is empty.

Sources:
- Reinhard Diestel, *Graph Theory*, 6th ed., §1.2, p. 5.
- A. Alt et al., *Our Very Own Graph Theory Book: MATH 795, Fall 2020*,
  [§1.3, Degree and neighborhood](https://math.oscarlevin.com/math795-fall20/sec_intro-properties.html#p-76),
  for $\varepsilon(G)=|E|/|V|$; the value $0$ for an empty vertex set is a convention adopted
  here. -/
noncomputable def edgesPerVertex (G : SimpleGraph V) : ℚ :=
  (Nat.card G.edgeSet : ℚ) / Fintype.card V

private theorem edgesPerVertex_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgesPerVertex = (G.edgeFinset.card : ℚ) / Fintype.card V := by
  rw [edgesPerVertex, edgeFinset_card, Nat.card_eq_fintype_card]

private theorem edgesPerVertex_congr {G : SimpleGraph V} {J : SimpleGraph W} (e : G ≃g J) :
    G.edgesPerVertex = J.edgesPerVertex := by
  rw [edgesPerVertex, edgesPerVertex, Nat.card_congr e.mapEdgeSet, Fintype.card_congr e.toEquiv]

-- Deleting a vertex of degree at most the current ratio cannot lower that ratio.
open Classical in
private theorem edgesPerVertex_le_delete (G : SimpleGraph V) [DecidableEq V] [DecidableRel G.Adj]
    [Nontrivial V] (v : V) (hv : (G.degree v : ℚ) ≤ G.edgesPerVertex) :
    G.edgesPerVertex ≤ (G.induce ({v} : Set V)ᶜ).edgesPerVertex := by
  classical
  let J := G.induce ({v} : Set V)ᶜ
  have hn := Fintype.one_lt_card (α := V)
  have hcard : Fintype.card (↑({v} : Set V)ᶜ) + 1 = Fintype.card V := by
    rw [Fintype.card_compl_set, Set.card_singleton]; omega
  have hJpos : 0 < Fintype.card (↑({v} : Set V)ᶜ) := by omega
  have he : J.edgeFinset.card + G.degree v = G.edgeFinset.card := by
    dsimp only [J]
    rw [card_edgeFinset_induce_compl_singleton, card_edgeFinset_deleteIncidenceSet,
      Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)]
  have hcQ : (Fintype.card (↑({v} : Set V)ᶜ) : ℚ) + 1 = Fintype.card V := by exact_mod_cast hcard
  have heQ : (J.edgeFinset.card : ℚ) + G.degree v = G.edgeFinset.card := by exact_mod_cast he
  rw [edgesPerVertex_eq, le_div_iff₀ (by positivity)] at hv
  change G.edgesPerVertex ≤ J.edgesPerVertex
  rw [edgesPerVertex_eq, edgesPerVertex_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  rw [← hcQ, ← heQ] at hv ⊢
  nlinarith only [hv]

open Classical in
/-- **A subgraph of large minimum degree without loss of density.** Every finite simple graph $G$
with at least one edge has a subgraph $H$ such that $\delta(H)>\varepsilon(H)\ge\varepsilon(G)$,
where $\delta$ is minimum degree and $\varepsilon$ is the number of edges per vertex.

Sources:
- Reinhard Diestel, *Graph Theory*, 6th ed., Proposition 1.2.2, p. 6.
- A. Alt et al., *Our Very Own Graph Theory Book: MATH 795, Fall 2020*,
  [§1.3, Proposition 1.3.2](https://math.oscarlevin.com/math795-fall20/sec_intro-properties.html#prop-avg-deg). -/
theorem exists_subgraph_edgesPerVertex_lt_minDegree (G : SimpleGraph V) (hG : G.edgeSet.Nonempty) :
    ∃ H : G.Subgraph, H.coe.edgesPerVertex < H.coe.minDegree ∧
      G.edgesPerVertex ≤ H.coe.edgesPerVertex := by
  classical
  -- Among all subgraphs with no loss of density, take one of smallest order.
  let P (n : ℕ) := ∃ H : G.Subgraph, Fintype.card H.verts = n ∧
    G.edgesPerVertex ≤ H.coe.edgesPerVertex
  have hex : ∃ n, P n := ⟨_, ⊤, rfl, (edgesPerVertex_congr Subgraph.topIso).ge⟩
  obtain ⟨H, hsize, hratio⟩ := Nat.find_spec hex
  refine ⟨H, ?_, hratio⟩
  have hpos : 0 < G.edgesPerVertex := by
    obtain ⟨a, b, hab⟩ := ne_bot_iff_exists_adj.mp (edgeSet_nonempty.mp hG)
    have : Nonempty V := ⟨a⟩
    have : Nonempty G.edgeSet := hG.to_subtype
    exact div_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hH : H.coe ≠ ⊥ := by
    intro he
    have := hpos.trans_le hratio
    simp [he, edgesPerVertex] at this
  obtain ⟨x, y, hxy⟩ := ne_bot_iff_exists_adj.mp hH
  have : Nontrivial H.verts := nontrivial_of_ne x y hxy.ne
  by_contra! hle
  obtain ⟨v, hv⟩ := H.coe.exists_minimal_degree_vertex
  let f := H.coeCopy.comp (Copy.induce H.coe ({v} : Set H.verts)ᶜ)
  have hdel := edgesPerVertex_le_delete H.coe v (hv ▸ hle)
  have hmin := Nat.find_min' hex (show P (Fintype.card f.toSubgraph.verts) from
    ⟨f.toSubgraph, rfl, hratio.trans (hdel.trans (edgesPerVertex_congr f.isoToSubgraph).le)⟩)
  have hc := Fintype.card_congr f.isoToSubgraph.toEquiv
  rw [Fintype.card_compl_set, Set.card_singleton] at hc
  have := Fintype.one_lt_card (α := H.verts)
  omega

/-- **A long path and a long cycle from minimum degree.** Every finite nonempty simple graph $G$
with minimum degree $\delta(G)$ contains a path of length $\delta(G)$. If $\delta(G)\ge 2$, it
also contains a cycle of length at least $\delta(G)+1$.

Sources:
- Reinhard Diestel, *Graph Theory*, 6th ed., Proposition 1.3.1, p. 8.
- A. Alt et al., *Our Very Own Graph Theory Book: MATH 795, Fall 2020*,
  [§1.3, Proposition 1.3.5](https://math.oscarlevin.com/math795-fall20/sec_intro-properties.html#prop-longest-path),
  for a path of length at least $\delta(G)$ and the cycle; a path of length exactly $\delta(G)$
  is not stated there and is proved here. -/
theorem exists_path_and_cycle_of_minDegree (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    (∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = G.minDegree) ∧
      (2 ≤ G.minDegree → ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ G.minDegree + 1 ≤ c.length) := by
  classical
  obtain ⟨a, b, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  by_cases hzero : G.minDegree = 0
  · exact ⟨⟨a, a, .nil, .nil, hzero.symm⟩, by omega⟩
  -- Fewer than δ neighbours can occupy the first δ − 1 positions after the start.
  let early := (Finset.range (G.minDegree - 1)).image (fun j ↦ p.getVert (j + 1))
  have hsmall : early.card < (G.neighborFinset a).card := by
    calc
      early.card ≤ (Finset.range (G.minDegree - 1)).card := Finset.card_image_le
      _ = G.minDegree - 1 := Finset.card_range _
      _ < G.minDegree := by omega
      _ ≤ (G.neighborFinset a).card := by
        rw [card_neighborFinset_eq_degree]
        exact G.minDegree_le_degree a
  obtain ⟨w, hw, hwlate⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
  have hadj := (G.mem_neighborFinset a w).mp hw
  have hmem : w ∈ p.support := by
    by_contra hn
    have := hmax _ _ (p.cons hadj.symm) (hp.cons hn)
    simp at this
  obtain ⟨i, hi, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp hmem
  have hi₀ : i ≠ 0 := by rintro rfl; exact hadj.ne (p.getVert_zero.symm.trans hi)
  have hfar : G.minDegree ≤ i := by
    by_contra! h
    apply hwlate
    exact Finset.mem_image.mpr ⟨i - 1, Finset.mem_range.mpr (by omega), by
      simpa [Nat.sub_one_add_one hi₀] using hi⟩
  refine ⟨⟨a, _, p.take G.minDegree, hp.take _, by simp [Walk.take_length, hfar.trans hlen]⟩, ?_⟩
  intro htwo
  let c := (p.take i).concat (hi ▸ hadj.symm)
  have hlen' : c.length = i + 1 := by simp [c, Walk.take_length, hlen]
  refine ⟨a, c, Walk.isCycle_iff_isPath_dropLast_and_le_length.mpr ⟨?_, by omega⟩, by omega⟩
  simpa [c, Walk.dropLast_concat] using hp.take i

end SimpleGraph
