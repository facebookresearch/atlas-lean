/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# An incident-weight lower bound for spanning trees

A weight on unordered pairs specifies a weighted complete graph. Diagonal weights are ignored.
Rooting a spanning tree charges a distinct incident edge to every vertex except the root.

Source: S. A. Chowdhury et al., *Bioinformatics* 29 (2013), §2.4, Theorem 3, inequality (1),
<https://doi.org/10.1093/bioinformatics/btt205>.
-/

@[expose] public noncomputable section

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V]

open Classical in
/-- Sum of the weights of the unordered edges of a finite simple graph, each counted once. -/
def edgeWeightSum (G : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ := ∑ e ∈ G.edgeFinset, w e

open Classical in
/-- Least off-diagonal weight incident to `v` in the complete graph on at least two vertices. -/
def minIncidentWeight [Nontrivial V] (w : Sym2 V → ℝ) (v : V) : ℝ :=
  ((univ.erase v).image fun u => w s(v, u)).min' <| by
    obtain ⟨u, hu⟩ := exists_ne v
    exact Nonempty.image ⟨u, by simpa using hu⟩ _

theorem minIncidentWeight_le [Nontrivial V] (w : Sym2 V → ℝ) {v u : V} (h : u ≠ v) :
    minIncidentWeight w v ≤ w s(v, u) := by
  classical
  exact min'_le _ _ (mem_image_of_mem _ (mem_erase.mpr ⟨h, mem_univ _⟩))

theorem le_minIncidentWeight [Nontrivial V] (w : Sym2 V → ℝ) (v : V) {k : ℝ}
    (h : ∀ u ≠ v, k ≤ w s(v, u)) : k ≤ minIncidentWeight w v := by
  classical
  apply le_min'
  intro z hz
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hz
  exact h u (ne_of_mem_erase hu)

omit [Fintype V] in
private theorem exists_closer_neighbor {G : SimpleGraph V} (hG : G.Connected)
    {v r : V} (h : v ≠ r) : ∃ u, G.Adj v u ∧ G.dist u r < G.dist v r := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist v r
  cases p with
  | nil => exact (h rfl).elim
  | @cons _ u _ hvu q =>
    exact ⟨u, hvu, (G.dist_le q).trans_lt (by rw [← hp, Walk.length_cons]; omega)⟩

open Classical in
private theorem IsTree.exists_parent_edges {G : SimpleGraph V} (hG : G.IsTree) (r : V) :
    ∃ p : V → V, (∀ v ≠ r, G.Adj v (p v)) ∧
      Set.InjOn (fun v => s(v, p v)) (↑(univ.erase r) : Set V) ∧
      (univ.erase r).image (fun v => s(v, p v)) = G.edgeFinset := by
  let p (v : V) := if h : v = r then r else (exists_closer_neighbor hG.connected h).choose
  have hp (v : V) (h : v ≠ r) : G.Adj v (p v) ∧ G.dist (p v) r < G.dist v r := by
    simpa [p, h] using (exists_closer_neighbor hG.connected h).choose_spec
  have hinj : Set.InjOn (fun v => s(v, p v)) (↑(univ.erase r) : Set V) := by
    intro a ha b hb he
    rcases Sym2.eq_iff.mp he with h | ⟨hab, hba⟩
    · exact h.1
    · have ha' := (hp a (ne_of_mem_erase ha)).2
      have hb' := (hp b (ne_of_mem_erase hb)).2
      rw [hba] at ha'
      rw [← hab] at hb'
      exact (lt_asymm ha' hb').elim
  refine ⟨p, fun v h => (hp v h).1, hinj, eq_of_subset_of_card_le ?_ ?_⟩
  · intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.mp he
    exact G.mem_edgeFinset.mpr ((hp _ (ne_of_mem_erase hv)).1)
  · rw [card_image_of_injOn hinj, card_erase_of_mem (mem_univ r), card_univ]
    have := hG.card_edgeFinset
    omega

/-- Rooting an undirected tree at `r` pays at least the least incident weight for every other
vertex. No sign condition or triangle inequality on the edge weights is needed. -/
theorem IsTree.sum_minIncidentWeight_sub_le [Nontrivial V] {G : SimpleGraph V} (hG : G.IsTree)
    (w : Sym2 V → ℝ) (r : V) :
    (∑ v, minIncidentWeight w v) - minIncidentWeight w r ≤ G.edgeWeightSum w := by
  classical
  obtain ⟨p, hp, hinj, hedges⟩ := hG.exists_parent_edges r
  rw [← sum_erase_add _ _ (mem_univ r), add_sub_cancel_right, edgeWeightSum, ← hedges,
    sum_image hinj]
  exact sum_le_sum fun v hv => minIncidentWeight_le w (hp v (ne_of_mem_erase hv)).ne.symm

open Classical in
/-- **Eligible-root lower bound.** If every leaf of a spanning tree of a complete weighted graph
is in `E`, the tree weight is at least the sum of the off-diagonal incident minima minus their
maximum over `E`. In particular this holds for a minimum spanning tree with these eligible leaves.
The ambient vertex type has at least two elements, so no minimum is taken over an empty row. -/
theorem IsTree.eligibleRoot_lowerBound [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsTree) (w : Sym2 V → ℝ) (E : Finset V) (hE : E.Nonempty)
    (hleaf : ∀ v, G.degree v = 1 → v ∈ E) :
    (∑ v, minIncidentWeight w v) - E.sup' hE (minIncidentWeight w) ≤ G.edgeWeightSum w := by
  obtain ⟨r, hr⟩ := hG.exists_vert_degree_one_of_nontrivial
  exact (sub_le_sub_left (le_sup' (minIncidentWeight w) (hleaf r hr)) _).trans
    (hG.sum_minIncidentWeight_sub_le w r)

/-- A tree with constant weight `c` on its edges has weight `(card V - 1) * c`. -/
theorem IsTree.edgeWeightSum_of_eq_const {G : SimpleGraph V} (hG : G.IsTree)
    (w : Sym2 V → ℝ) (c : ℝ) (h : ∀ e ∈ G.edgeSet, w e = c) :
    G.edgeWeightSum w = (Fintype.card V - 1 : ℕ) • c := by
  classical
  rw [edgeWeightSum, sum_congr rfl (fun e he => h e (G.mem_edgeFinset.mp he)), sum_const]
  congr 1
  have := hG.card_edgeFinset
  omega

end SimpleGraph
