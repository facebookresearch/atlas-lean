/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BipartiteSubgraphDegreeThreeTriangleFreeDefs

namespace MetaMathlibExt.Complexity.NPComplete.BipartiteSubgraphDegreeThreeTriangleFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BipartiteSubgraphDegreeThreeTriangleFreeInstance) :
    bipartiteSubgraphDegreeThreeTriangleFreeDec (bitEncode i) = true ↔
      WellFormed i ∧ BipartiteSubgraphDegreeThreeTriangleFreeFeasible i := by
  simp [bipartiteSubgraphDegreeThreeTriangleFreeDec, bitDecode_bitEncode]

/-- The 5-cycle `0 - 1 - 2 - 3 - 4 - 0` as an edge list. -/
private abbrev c5Edges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]

/-- The 5-cycle with bound `K`. -/
private abbrev c5 (K : ℕ) : BipartiteSubgraphDegreeThreeTriangleFreeInstance := (5, c5Edges, K)

open Classical in
/-- A vertex whose neighbors lie in `s` has degree at most `|s|`. -/
private theorem degree_le_of_subset {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (s : Finset (Fin n)) (h : ∀ w, G.Adj v w → w ∈ s) : G.degree v ≤ s.card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact Finset.card_le_card fun w hw => h w ((SimpleGraph.mem_neighborFinset _ _ _).1 hw)

/-- An edge graph with no three pairwise adjacent vertices has no triangle. -/
private theorem cliqueFree_three {n : ℕ} (es : List (ℕ × ℕ))
    (h : ∀ a b c : Fin n, (Cslib.Complexity.Karp.edgeGraph n es).Adj a b →
      (Cslib.Complexity.Karp.edgeGraph n es).Adj a c →
      (Cslib.Complexity.Karp.edgeGraph n es).Adj b c → False) :
    (Cslib.Complexity.Karp.edgeGraph n es).CliqueFree 3 := by
  intro t ht
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.1 ht.card_eq
  exact h a b c (ht.1 (by simp) (by simp) hab) (ht.1 (by simp) (by simp) hac)
    (ht.1 (by simp) (by simp) hbc)

set_option synthInstance.maxSize 1024 in
/-- In the 5-cycle the neighbors of `v` are among `v + 1` and `v - 1`. -/
private theorem c5_nbrs : ∀ v w : Fin 5,
    v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ c5Edges ∨ ((w : ℕ), (v : ℕ)) ∈ c5Edges) →
      w ∈ ({v + 1, v - 1} : Finset (Fin 5)) := by
  decide

set_option synthInstance.maxSize 1024 in
/-- No three vertices of the 5-cycle are pairwise adjacent. -/
private theorem c5_no_triangle : ∀ a b c : Fin 5,
    a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ c5Edges ∨ ((b : ℕ), (a : ℕ)) ∈ c5Edges) →
    a ≠ c ∧ (((a : ℕ), (c : ℕ)) ∈ c5Edges ∨ ((c : ℕ), (a : ℕ)) ∈ c5Edges) →
    b ≠ c ∧ (((b : ℕ), (c : ℕ)) ∈ c5Edges ∨ ((c : ℕ), (b : ℕ)) ∈ c5Edges) → False := by
  decide

/-- The 5-cycle is a well-formed instance for `0 < K ≤ 5`: each vertex has two neighbors, and no
three vertices are pairwise adjacent. -/
private theorem c5_wellFormed (K : ℕ) (h0 : 0 < K) (h5 : K ≤ 5) : WellFormed (c5 K) := by
  refine ⟨⟨by dsimp only; decide, by dsimp only; decide⟩, fun v => ?_, ?_, h0, h5⟩
  · refine (degree_le_of_subset _ v {v + 1, v - 1} fun w hw => ?_).trans
      ((Finset.card_le_two).trans (by decide))
    change Cslib.Complexity.Karp.edgeGraph 5 c5Edges |>.Adj v w at hw
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at hw
    exact c5_nbrs v w hw
  · apply cliqueFree_three
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    exact c5_no_triangle

/-- The 5-cycle is an odd cycle: two colors cannot alternate around it. -/
private theorem c5_not_bipartite : ¬ (Cslib.Complexity.Karp.edgeGraph 5 c5Edges).IsBipartite := by
  rintro ⟨c⟩
  have adj : ∀ a b : Fin 5, ((a : ℕ), (b : ℕ)) ∈ c5Edges →
      (Cslib.Complexity.Karp.edgeGraph 5 c5Edges).Adj a b := fun a b h =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun hab => by subst hab; revert h; revert a; decide,
      Or.inl h⟩
  have h01 := c.valid (adj 0 1 (by decide))
  have h12 := c.valid (adj 1 2 (by decide))
  have h23 := c.valid (adj 2 3 (by decide))
  have h34 := c.valid (adj 3 4 (by decide))
  have h04 := c.valid (adj 0 4 (by decide))
  have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; have := (c 3).isLt
  have := (c 4).isLt
  simp only [ne_eq, Fin.ext_iff] at h01 h12 h23 h34 h04
  omega

/-- Keeping all five edges of the 5-cycle leaves an odd cycle, so bound `5` fails. -/
private theorem c5_infeasible : ¬ BipartiteSubgraphDegreeThreeTriangleFreeFeasible (c5 5) := by
  rintro ⟨es, hsub, hlen, hbip⟩
  have heq : es = c5Edges := hsub.eq_of_length_le hlen
  subst heq
  exact c5_not_bipartite hbip

/-- Dropping one edge of the 5-cycle leaves a path, which is bipartite. -/
private theorem c5_four_feasible : BipartiteSubgraphDegreeThreeTriangleFreeFeasible (c5 4) := by
  refine ⟨[(0, 1), (1, 2), (2, 3), (3, 4)], by decide, by decide,
    ⟨SimpleGraph.Coloring.mk (fun v => ⟨(v : ℕ) % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩⟩
  intro u v h
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
  revert u v
  decide

/-- The decision problem accepts the encoding of `c5 4`. -/
example : bipartiteSubgraphDegreeThreeTriangleFreeDec (bitEncode (c5 4)) = true := by
  simp [bipartiteSubgraphDegreeThreeTriangleFreeDec, bitDecode_bitEncode,
    c5_wellFormed 4 (by decide) (by decide), c5_four_feasible]

/-- It rejects the encoding of the well-formed instance `c5 5`. -/
example : WellFormed (c5 5) ∧
    bipartiteSubgraphDegreeThreeTriangleFreeDec (bitEncode (c5 5)) = false :=
  ⟨c5_wellFormed 5 (by decide) le_rfl, by
    simp [bipartiteSubgraphDegreeThreeTriangleFreeDec, bitDecode_bitEncode, c5_infeasible]⟩

/-- Malformed: the triangle. Two of its edges form a path, which is bipartite, so the
feasibility predicate alone accepts it with bound `2`; the triangle-free clause rejects it. -/
example : BipartiteSubgraphDegreeThreeTriangleFreeFeasible
      ((3, [(0, 1), (1, 2), (0, 2)], 2) : BipartiteSubgraphDegreeThreeTriangleFreeInstance) ∧
    ¬ WellFormed
      ((3, [(0, 1), (1, 2), (0, 2)], 2) : BipartiteSubgraphDegreeThreeTriangleFreeInstance) := by
  refine ⟨⟨[(0, 1), (1, 2)], by decide, by decide,
    ⟨SimpleGraph.Coloring.mk (fun v => ⟨(v : ℕ) % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩⟩, ?_⟩
  · intro u v h
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
    revert u v
    decide
  · rintro ⟨-, -, hfree, -⟩
    apply hfree {0, 1, 2}
    refine ⟨?_, by decide⟩
    intro a ha b hb hab
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> simp_all

/-- Malformed: the bound `3` exceeds the number of edges of the path, and the bound `0`. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2)], 3) :
      BipartiteSubgraphDegreeThreeTriangleFreeInstance) ∧
    ¬ WellFormed ((3, [(0, 1), (1, 2)], 0) : BipartiteSubgraphDegreeThreeTriangleFreeInstance) :=
  ⟨fun h => absurd h.2.2.2.2 (by decide), fun h => absurd h.2.2.2.1 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : bipartiteSubgraphDegreeThreeTriangleFreeDec [true] = false := by
  have h : bitDecode (α := BipartiteSubgraphDegreeThreeTriangleFreeInstance) [true] = none := rfl
  simp [bipartiteSubgraphDegreeThreeTriangleFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.BipartiteSubgraphDegreeThreeTriangleFree
