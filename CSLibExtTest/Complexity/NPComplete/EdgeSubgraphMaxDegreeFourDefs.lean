/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EdgeSubgraphMaxDegreeFourDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.EdgeSubgraphMaxDegreeFour

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open EdgeSubgraph (EdgeSubgraphInstance Graph EdgeSubgraphFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : EdgeSubgraphInstance) :
    edgeSubgraphMaxDegreeFourDec (bitEncode i) = true ↔ WellFormed i ∧ EdgeSubgraphFeasible i := by
  simp [edgeSubgraphMaxDegreeFourDec, bitDecode_bitEncode]

/-- Adjacency in an edge-list graph: distinct vertices with the edge listed in either
orientation. -/
private theorem adj_iff {n : ℕ} (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) := by
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- A walk between distinct vertices starts with an edge at its first vertex. -/
private theorem first_adj {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (h : u ≠ v) : ∃ w, G.Adj u w ∧ s(u, w) ∈ p.edges := by
  cases p with
  | nil => exact absurd rfl h
  | cons ha p => exact ⟨_, ha, by simp⟩

/-- The edges of the path `0 - 1 - 2` are `s(0, 1)` and `s(1, 2)`. -/
private theorem path_edge (e : Sym2 (Fin 3))
    (he : e ∈ (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)]).edgeSet) :
    e = s(0, 1) ∨ e = s(1, 2) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet, adj_iff] at he
    revert he
    revert a b
    decide

open Classical in
/-- A single edge `0 - 1` on `n ≥ 2` vertices, induced on its two ends, is the line graph of the
path `0 - 1 - 2`: both are a single edge. -/
private theorem edge_isLineGraph (n : ℕ) (hn : 2 ≤ n) :
    MetaMathlibExt.SimpleGraph.IsLineGraph
      ((Cslib.Complexity.Karp.edgeGraph n [(0, 1)]).induce
        (Cslib.Complexity.Karp.edgeGraph n [(0, 1)]).support) := by
  set G := Cslib.Complexity.Karp.edgeGraph n [(0, 1)] with hG
  set H := Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)] with hH
  have hsupp : ∀ v : Fin n, v ∈ G.support → (v : ℕ) = 0 ∨ (v : ℕ) = 1 := by
    intro v hv
    obtain ⟨w, hw⟩ := (SimpleGraph.mem_support _).1 hv
    rw [hG, adj_iff] at hw
    simp only [List.mem_singleton, Prod.mk.injEq] at hw
    omega
  have h01 : G.Adj ⟨0, by omega⟩ ⟨1, by omega⟩ := (adj_iff _ _ _).2 (by simp)
  have e01 : s((0 : Fin 3), 1) ∈ H.edgeSet := (adj_iff _ _ _).2 (by decide)
  have e12 : s((1 : Fin 3), 2) ∈ H.edgeSet := (adj_iff _ _ _).2 (by decide)
  let f : G.support → H.edgeSet := fun v => if (v : ℕ) = 0 then ⟨_, e01⟩ else ⟨_, e12⟩
  have hf : Function.Bijective f := by
    refine ⟨fun u v huv => ?_, fun e => ?_⟩
    · rcases hsupp u u.2 with hu | hu <;> rcases hsupp v v.2 with hv | hv
      · exact Subtype.ext (Fin.ext (hu.trans hv.symm))
      · simp [f, hu, hv] at huv
      · simp [f, hu, hv] at huv
      · exact Subtype.ext (Fin.ext (hu.trans hv.symm))
    · rcases path_edge e.1 e.2 with h | h
      · exact ⟨⟨⟨0, by omega⟩, (SimpleGraph.mem_support _).2 ⟨_, h01⟩⟩, Subtype.ext (by simp [f,
          h])⟩
      · exact ⟨⟨⟨1, by omega⟩, (SimpleGraph.mem_support _).2 ⟨_, h01.symm⟩⟩,
          Subtype.ext (by simp [f, h])⟩
  refine ⟨3, H, ⟨{ toEquiv := Equiv.ofBijective f hf, map_rel_iff' := fun {u v} => ?_ }⟩⟩
  simp only [Equiv.ofBijective_apply, SimpleGraph.lineGraph_adj_iff_exists,
    SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
  have f0 : ∀ a : G.support, (a : ℕ) = 0 → f a = ⟨_, e01⟩ := fun a ha => by simp [f, ha]
  have f1 : ∀ a : G.support, (a : ℕ) = 1 → f a = ⟨_, e12⟩ := fun a ha => by simp [f, ha]
  have same : ∀ a b : G.support, (a : ℕ) = b → a = b := fun a b h => Subtype.ext (Fin.ext h)
  rcases hsupp u u.2 with hu | hu <;> rcases hsupp v v.2 with hv | hv
  · obtain rfl := same u v (hu.trans hv.symm)
    simp
  · rw [f0 u hu, f1 v hv]
    exact iff_of_true ⟨fun h => absurd (congrArg Subtype.val h)
      (show s((0 : Fin 3), 1) ≠ s(1, 2) by decide), 1, by simp, by simp⟩
      ((adj_iff _ _ _).2 ⟨fun h => by rw [Fin.ext_iff] at h; omega, Or.inl (by simp [hu, hv])⟩)
  · rw [f1 u hu, f0 v hv]
    exact iff_of_true ⟨fun h => absurd (congrArg Subtype.val h)
      (show s((1 : Fin 3), 2) ≠ s(0, 1) by decide), 1, by simp, by simp⟩
      ((adj_iff _ _ _).2 ⟨fun h => by rw [Fin.ext_iff] at h; omega, Or.inr (by simp [hu, hv])⟩)
  · obtain rfl := same u v (hu.trans hv.symm)
    simp

/-- A claw, a centre adjacent to three pairwise non-adjacent vertices, is not in a line graph:
two of the three edges meeting the centre's edge share an endpoint. -/
private theorem not_isLineGraph_of_claw {V : Type*} [Fintype V] (G : SimpleGraph V) (c x y z : V)
    (hx : G.Adj c x) (hy : G.Adj c y) (hz : G.Adj c z)
    (hxy : ¬ G.Adj x y) (hxz : ¬ G.Adj x z) (hyz : ¬ G.Adj y z)
    (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z) : ¬ MetaMathlibExt.SimpleGraph.IsLineGraph G := by
  rintro ⟨k, H, ⟨e⟩⟩
  have meet : ∀ i, G.Adj c i → ∃ v, v ∈ (e c : Sym2 (Fin k)) ∧ v ∈ (e i : Sym2 (Fin k)) :=
    fun i h => (SimpleGraph.lineGraph_adj_iff_exists.1 (e.map_adj_iff.2 h)).2
  have apart : ∀ i j, i ≠ j → ¬ G.Adj i j → ∀ v,
      v ∈ (e i : Sym2 (Fin k)) → v ∈ (e j : Sym2 (Fin k)) → False := by
    intro i j hij hn v hvi hvj
    have hne : e i ≠ e j := fun h => hij (e.injective h)
    exact hn (e.map_adj_iff.1 (SimpleGraph.lineGraph_adj_iff_exists.2 ⟨hne, v, hvi, hvj⟩))
  obtain ⟨a, ha, ha1⟩ := meet x hx
  obtain ⟨b, hb, hb2⟩ := meet y hy
  obtain ⟨d, hd, hd3⟩ := meet z hz
  by_cases hab : a = b
  · subst hab
    exact apart x y nxy hxy a ha1 hb2
  have hc : (e c : Sym2 (Fin k)) = s(a, b) := (Sym2.mem_and_mem_iff hab).1 ⟨ha, hb⟩
  rw [hc, Sym2.mem_iff] at hd
  rcases hd with rfl | rfl
  · exact apart x z nxz hxz _ ha1 hd3
  · exact apart y z nyz hyz _ hb2 hd3

/-- An edge `0 - 1` and the bound `1`. -/
private abbrev edge : EdgeSubgraphInstance := (2, [(0, 1)], 1)

/-- The star with centre `0` and five leaves, and the bound `1`. -/
private abbrev star : EdgeSubgraphInstance := (6, [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)], 1)

open Classical in
/-- `edge` is well formed: every vertex has at most one neighbour. -/
private theorem edge_wellFormed : WellFormed edge := by
  refine ⟨by unfold EdgeSubgraph.WellFormed; decide, fun v => ?_⟩
  refine (Set.ncard_le_ncard (Set.subset_univ _)).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  decide

open Classical in
/-- The decision problem accepts the encoding of `edge`. -/
example : edgeSubgraphMaxDegreeFourDec (bitEncode edge) = true := by
  have hf : EdgeSubgraphFeasible edge :=
    ⟨[(0, 1)], List.Sublist.refl _, le_rfl, edge_isLineGraph 2 le_rfl⟩
  simp [edgeSubgraphMaxDegreeFourDec, bitDecode_bitEncode, edge_wellFormed, hf]

open Classical in
/-- The restriction: `star` is a well-formed and feasible EDGE-SUBGRAPH instance (its edge `0 - 1`
is a line graph), but the centre has five neighbours, so this problem rejects it. -/
example : EdgeSubgraph.WellFormed star ∧ EdgeSubgraphFeasible star ∧
    edgeSubgraphMaxDegreeFourDec (bitEncode star) = false := by
  have hw : ¬ WellFormed star := by
    rintro ⟨-, h⟩
    have h0 := h 0
    have hsub : (({1, 2, 3, 4, 5} : Finset (Fin 6)) : Set (Fin 6)) ⊆
        (Graph star).neighborSet 0 := by
      intro u hu
      rw [Finset.mem_coe] at hu
      rw [SimpleGraph.mem_neighborSet, Graph, adj_iff]
      revert hu
      revert u
      decide
    have h5 := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset] at h5
    exact absurd (h5.trans h0) (by decide)
  refine ⟨by unfold EdgeSubgraph.WellFormed; decide,
    ⟨[(0, 1)], by decide, le_rfl, edge_isLineGraph 6 (by decide)⟩, ?_⟩
  simp [edgeSubgraphMaxDegreeFourDec, bitDecode_bitEncode, hw]

open Classical in
/-- It rejects the encoding of the well-formed claw with the bound `3`: all three edges form a
claw, which is not a line graph. -/
example : edgeSubgraphMaxDegreeFourDec
    (bitEncode ((4, [(0, 1), (0, 2), (0, 3)], 3) : EdgeSubgraphInstance)) = false := by
  have hinf : ¬ EdgeSubgraphFeasible ((4, [(0, 1), (0, 2), (0, 3)], 3) : EdgeSubgraphInstance) := by
    rintro ⟨es, hsub, hlen, hl⟩
    obtain rfl := hsub.eq_of_length_le hlen
    set G := Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (0, 2), (0, 3)]
    have a01 : G.Adj 0 1 := (adj_iff _ _ _).2 (by decide)
    have a02 : G.Adj 0 2 := (adj_iff _ _ _).2 (by decide)
    have a03 : G.Adj 0 3 := (adj_iff _ _ _).2 (by decide)
    have m : ∀ v : Fin 4, v ∈ G.support := fun v => (SimpleGraph.mem_support _).2 (by
      fin_cases v
      exacts [⟨1, a01⟩, ⟨0, a01.symm⟩, ⟨0, a02.symm⟩, ⟨0, a03.symm⟩])
    refine absurd hl (not_isLineGraph_of_claw (G.induce G.support) ⟨0, m 0⟩ ⟨1, m 1⟩ ⟨2, m 2⟩
      ⟨3, m 3⟩ a01 a02 a03 ?_ ?_ ?_ (by simp) (by simp) (by simp))
    all_goals
      simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
      rw [adj_iff]
      decide
  simp [edgeSubgraphMaxDegreeFourDec, bitDecode_bitEncode, hinf]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : edgeSubgraphMaxDegreeFourDec [true] = false := by
  have h : bitDecode (α := EdgeSubgraphInstance) [true] = none := rfl
  simp [edgeSubgraphMaxDegreeFourDec, h]

end MetaMathlibExt.Complexity.NPComplete.EdgeSubgraphMaxDegreeFour
