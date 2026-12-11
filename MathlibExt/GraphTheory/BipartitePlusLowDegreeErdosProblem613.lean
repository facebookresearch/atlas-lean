/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Order.Interval.Finset.Fin

/-!
# A counterexample to Erdős Problem 613

For `n = 5`, take the disjoint union of the joins of a five-vertex independent set with
`K₂` and with `K₃`, respectively, and add a universal vertex. This gives 16 vertices and
44 edges. If the universal vertex does not have five neighbours of its own colour, one of
the two blocks has at least six vertices of the other colour. One of these belongs to the
clique of that block and sees the other five. In a union with a bipartite graph, these
monochromatic edges must all be in the other graph.

## References

* Oleg Pikhurko, *Size Ramsey numbers of stars versus 3-chromatic graphs*, Combinatorica
  21(3) (2001), 403–412, §2, proof of Theorem 1(1), in particular `n = 2 + 3` on p. 405.
  https://pikhurko.github.io/E/Pikhurko01c.pdf
* Terence Tao independently formalized the edge-colouring argument for the same witness:
  https://www.erdosproblems.com/forum/thread/613#post-1678.

Source: T. F. Bloom, Erdős Problems, Problem #613, https://www.erdosproblems.com/613 (status
DISPROVED (LEAN)). UnsolvedMath record UM-30006951 (`EP-613`), dataset ulamai/UnsolvedMath v1.8.0,
CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.BipartitePlusLowDegreeErdosProblem613Wanted

open Finset SimpleGraph

/-- Erdős Problem 613 (Faudree's conjecture, in Erdős' form): for `n ≥ 3`, every graph with exactly
`C(2n+1, 2) - C(n, 2) - 1` edges is the union of a bipartite graph and a graph of maximum degree
less than `n`. -/
def bipartitePlusLowDegreeDecomposition : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (m : ℕ) (G : SimpleGraph (Fin m)),
    G.edgeSet.ncard = (2 * n + 1).choose 2 - n.choose 2 - 1 →
      ∃ B D : SimpleGraph (Fin m), G = B ⊔ D ∧ B.IsBipartite ∧
        ∀ v, (D.neighborSet v).ncard < n

/-- **Pikhurko's witness graph.** Vertex `0` is universal; the blocks `1` through `7` and `8`
through `15` each consist of a clique (the first two and first three vertices, respectively)
joined to five independent vertices. There are no edges between the blocks. -/
def pikhurko613Graph : SimpleGraph (Fin 16) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0 ∨
    (u.val ≤ 7 ∧ v.val ≤ 7 ∧ (u.val ≤ 2 ∨ v.val ≤ 2)) ∨
    (8 ≤ u.val ∧ 8 ≤ v.val ∧ (u.val ≤ 10 ∨ v.val ≤ 10)))
  symm := ⟨by
    intro u v h
    simpa only [ne_comm, and_assoc, and_comm, and_left_comm, or_assoc, or_comm,
      or_left_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel pikhurko613Graph.Adj := fun u v => by
  unfold pikhurko613Graph
  dsimp
  infer_instance

/-- **Neighbourhoods of Pikhurko's witness.** The hub sees all other vertices, each clique
vertex sees the hub and the rest of its block, and each independent vertex sees only the hub
and its block's clique. -/
theorem pikhurko613Graph_neighborFinset (v : Fin 16) :
    pikhurko613Graph.neighborFinset v =
      if v = 0 then univ.erase 0
      else if v.val ≤ 2 then (Icc 0 7).erase v
      else if v.val ≤ 7 then {0, 1, 2}
      else if v.val ≤ 10 then insert 0 ((Icc 8 15).erase v)
      else {0, 8, 9, 10} := by
  revert v
  decide +kernel

/-- **Edge count of Pikhurko's witness.** The two blocks contribute 11 and 18 edges and the
hub contributes 15, giving 44 edges. -/
theorem pikhurko613Graph_card_edgeFinset : pikhurko613Graph.edgeFinset.card = 44 := by
  decide +kernel

private theorem exists_adj_to_erase (s : Finset (Fin 16)) (left : Bool)
    (hblock : ∀ v ∈ s, v ≠ 0 ∧ (v.val ≤ 7 ↔ left = true)) (hcard : 6 ≤ s.card) :
    ∃ v ∈ s, ∀ w ∈ s.erase v, pikhurko613Graph.Adj v w := by
  let leaves : Finset (Fin 16) := if left then Icc 3 7 else Icc 11 15
  have hleaves : leaves.card = 5 := by cases left <;> decide +kernel
  have hn : ¬ s ⊆ leaves := fun h => by
    have := card_le_card h
    omega
  obtain ⟨v, hv, hv'⟩ := Finset.not_subset.mp hn
  refine ⟨v, hv, fun w hw => ?_⟩
  obtain ⟨hvw, hw⟩ := mem_erase.mp hw
  have ⟨hv0, hvb⟩ := hblock v hv
  have ⟨_, hwb⟩ := hblock w hw
  apply (mem_neighborFinset _ _ _).mp
  rw [pikhurko613Graph_neighborFinset]
  cases left with
  | false =>
    have hv7 : ¬ v.val ≤ 7 := by simpa using hvb
    have hw7 : ¬ w.val ≤ 7 := by simpa using hwb
    have hv15 := v.isLt
    have hv10 : v.val ≤ 10 := by
      have h : ¬ (11 ≤ v.val ∧ v.val ≤ 15) := by
        simp only [leaves, Bool.false_eq_true, ↓reduceIte, mem_Icc, Fin.le_def] at hv'
        exact hv'
      omega
    simp only [hv0, show ¬ v.val ≤ 2 by omega, hv7, hv10, ↓reduceIte]
    exact mem_insert_of_mem (mem_erase.mpr ⟨hvw, mem_Icc.mpr ⟨Nat.lt_of_not_ge hw7,
      Nat.le_of_lt_succ w.isLt⟩⟩)
  | true =>
    have hv7 : v.val ≤ 7 := hvb.mpr rfl
    have hw7 : w.val ≤ 7 := hwb.mpr rfl
    have hv2 : v.val ≤ 2 := by
      have h : ¬ (3 ≤ v.val ∧ v.val ≤ 7) := by
        simp only [leaves, ↓reduceIte, mem_Icc, Fin.le_def] at hv'
        exact hv'
      omega
    simp only [hv0, hv2, ↓reduceIte]
    exact mem_erase.mpr ⟨hvw, mem_Icc.mpr ⟨Fin.zero_le _, hw7⟩⟩

/-- **Two-colour obstruction of Pikhurko's witness.** Every two-colouring of its 16 vertices
has a vertex with at least five neighbours of its own colour. -/
theorem pikhurko613Graph_exists_monochromatic_neighbors (c : Fin 16 → Fin 2) :
    ∃ v, 5 ≤ ((pikhurko613Graph.neighborFinset v).filter (fun w => c w = c v)).card := by
  let others : Finset (Fin 16) := univ.erase 0
  by_cases h : 5 ≤ (others.filter fun w => c w = c 0).card
  · exact ⟨0, by simpa only [pikhurko613Graph_neighborFinset, ↓reduceIte] using h⟩
  let opposite := others.filter fun w => c w ≠ c 0
  have hcard : 11 ≤ opposite.card := by
    have hp := card_filter_add_card_filter_not (s := others) (fun w => c w = c 0)
    have ho : others.card = 15 := by decide +kernel
    change _ + opposite.card = others.card at hp
    omega
  let L := opposite.filter fun w => w.val ≤ 7
  let R := opposite.filter fun w => ¬ w.val ≤ 7
  have hsplit : L.card + R.card = opposite.card :=
    card_filter_add_card_filter_not (s := opposite) (fun w => w.val ≤ 7)
  have hob (s : Finset (Fin 16)) (left : Bool) (hs : s ⊆ opposite)
      (hblock : ∀ v ∈ s, v.val ≤ 7 ↔ left = true) (hsix : 6 ≤ s.card) :
      ∃ v, 5 ≤ ((pikhurko613Graph.neighborFinset v).filter (fun w => c w = c v)).card := by
    obtain ⟨v, hv, hadj⟩ := exists_adj_to_erase s left (fun w hw =>
      ⟨(mem_erase.mp (mem_filter.mp (hs hw)).1).1, hblock w hw⟩) hsix
    refine ⟨v, ?_⟩
    have hsame : ∀ a b d : Fin 2, a ≠ d → b ≠ d → a = b := by decide +kernel
    have hsub : s.erase v ⊆ (pikhurko613Graph.neighborFinset v).filter (fun w => c w = c v) := by
      intro w hw
      exact mem_filter.mpr ⟨(mem_neighborFinset _ _ _).mpr (hadj w hw),
        hsame _ _ (c 0) (mem_filter.mp (hs (mem_of_mem_erase hw))).2
          (mem_filter.mp (hs hv)).2⟩
    have hc := card_le_card hsub
    rw [card_erase_of_mem hv] at hc
    omega
  by_cases hL : 6 ≤ L.card
  · exact hob L true (filter_subset _ _) (fun v hv => by simpa using (mem_filter.mp hv).2) hL
  · exact hob R false (filter_subset _ _) (fun v hv => by simpa using (mem_filter.mp hv).2)
      (by omega)

/-- **Negation of Erdős Problem 613, as a statement.** It is not the case that for every natural
number $n \ge 3$, every simple graph $G$ on $\{0, \dots, m-1\}$, for any $m$, with exactly
$\binom{2n+1}{2} - \binom{n}{2} - 1$ edges is the union $G = B \cup D$ of a bipartite graph $B$ and
a graph $D$ on the same vertices in which every vertex has fewer than $n$ neighbours.

For `n = 5`, Pikhurko's graph with 44 edges is not the union of a bipartite graph and a graph of
maximum degree less than `5`.

Source: O. Pikhurko, Size Ramsey numbers of stars versus 3-chromatic graphs,
Combinatorica (2001), 403-412, p. 405, https://pikhurko.github.io/E/Pikhurko01c.pdf. -/
public theorem bipartitePlusLowDegreeDecomposition_refuted :
    ¬ bipartitePlusLowDegreeDecomposition := by
  classical
  intro h
  have hcount : pikhurko613Graph.edgeSet.ncard = (2 * 5 + 1).choose 2 - (5 : ℕ).choose 2 - 1 := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← edgeFinset_card,
      pikhurko613Graph_card_edgeFinset]
    decide
  obtain ⟨B, D, hG, ⟨c⟩, hD⟩ := h 5 (by decide) 16 pikhurko613Graph hcount
  obtain ⟨v, hv⟩ := pikhurko613Graph_exists_monochromatic_neighbors c
  have hsub : (pikhurko613Graph.neighborFinset v).filter (fun w => c w = c v) ⊆
      D.neighborFinset v := by
    intro w hw
    obtain ⟨hw, hcolor⟩ := mem_filter.mp hw
    have ha := (mem_neighborFinset _ _ _).mp hw
    rw [hG, sup_adj] at ha
    exact (mem_neighborFinset _ _ _).mpr (ha.resolve_left (fun hb => c.valid hb hcolor.symm))
  have hdegree := hv.trans (card_le_card hsub)
  rw [card_neighborFinset_eq_degree, ← ncard_neighborSet] at hdegree
  exact (not_lt_of_ge hdegree) (hD v)

end MathlibExt.GraphTheory.BipartitePlusLowDegreeErdosProblem613Wanted
