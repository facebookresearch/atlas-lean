/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.TriangularlyConnected
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # Tests for triangle-paths and triangularly connected subgraphs -/

@[expose] public section

open SimpleGraph

namespace MathlibExtTest.Combinatorics.SimpleGraph.TriangularlyConnected

/-! ### Small graphs -/

/-- The diamond on `Fin 4`: all pairs except `0` and `3` are adjacent, so it is the union of the
triangles `{0, 1, 2}` and `{1, 2, 3}`, which share the edge `s(1, 2)`. -/
def diamond : SimpleGraph (Fin 4) where
  Adj a b := a ≠ b ∧ ¬ (a = 0 ∧ b = 3) ∧ ¬ (a = 3 ∧ b = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2.2 ⟨h'.2, h'.1⟩, fun h' => h.2.1 ⟨h'.2, h'.1⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel diamond.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ¬ (a = 0 ∧ b = 3) ∧ ¬ (a = 3 ∧ b = 0)))

/-- The bowtie on `Fin 5`: the triangles `{0, 1, 2}` and `{2, 3, 4}` meet only in the vertex
`2`. -/
def bowtie : SimpleGraph (Fin 5) where
  Adj a b := a ≠ b ∧ ((a ≤ 2 ∧ b ≤ 2) ∨ (2 ≤ a ∧ 2 ≤ b))
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp And.symm And.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance : DecidableRel bowtie.Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((a ≤ 2 ∧ b ≤ 2) ∨ (2 ≤ a ∧ 2 ≤ b))))

/-- The path `0 - 1 - 2` on `Fin 3`, which has two edges and no triangle. -/
def path3 : SimpleGraph (Fin 3) where
  Adj a b := a.val + 1 = b.val ∨ b.val + 1 = a.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by omega⟩

instance : DecidableRel path3.Adj := fun a b =>
  inferInstanceAs (Decidable (a.val + 1 = b.val ∨ b.val + 1 = a.val))

/-! ### `IsEdgeOn` -/

example : IsEdgeOn ({0, 1, 2} : Finset (Fin 4)) s(0, 1) :=
  isEdgeOn_mk.2 ⟨by decide, by decide, by decide⟩

-- A loop is never an edge on a vertex set.
example : ¬ IsEdgeOn ({0, 1, 2} : Finset (Fin 4)) s(1, 1) := fun h => (isEdgeOn_mk.1 h).1 rfl

-- An endpoint outside the vertex set.
example : ¬ IsEdgeOn ({0, 1, 2} : Finset (Fin 4)) s(0, 3) := fun h =>
  absurd (isEdgeOn_mk.1 h).2.2 (by decide)

/-! ### `SharesOneEdge` and `SharesNoEdge` -/

example : SharesOneEdge ({0, 1, 2} : Finset (Fin 4)) {1, 2, 3} :=
  sharesOneEdge_iff.2 (by decide)

-- A triangle shares three edges with itself, not one.
example : ¬ SharesOneEdge ({0, 1, 2} : Finset (Fin 4)) {0, 1, 2} := by
  rw [sharesOneEdge_iff]
  decide

-- Two triangles meeting in one vertex share no edge.
example : ¬ SharesOneEdge ({0, 1, 2} : Finset (Fin 5)) {2, 3, 4} := by
  rw [sharesOneEdge_iff]
  decide

example : SharesNoEdge ({0, 1, 2} : Finset (Fin 5)) {2, 3, 4} :=
  sharesNoEdge_iff.2 (by decide)

example : ¬ SharesNoEdge ({0, 1, 2} : Finset (Fin 4)) {1, 2, 3} := by
  rw [sharesNoEdge_iff]
  decide

/-! ### `IsTrianglePath` -/

/-- Two triangles of a graph that share a single edge form a triangle-path. -/
theorem isTrianglePath_pair {V : Type*} {H : SimpleGraph V} {t t' : Finset V}
    (ht : H.IsNClique 3 t) (ht' : H.IsNClique 3 t') (h : SharesOneEdge t t') :
    H.IsTrianglePath ![t, t'] where
  isNClique i := by
    fin_cases i
    exacts [ht, ht']
  sharesOneEdge i j hij := by
    have hi := i.isLt
    have hj := j.isLt
    obtain rfl : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    obtain rfl : j = 1 := Fin.ext (by rw [Fin.val_one]; omega)
    exact h
  sharesNoEdge i j hij := by
    have hi := i.isLt
    have hj := j.isLt
    omega

/-- The two triangles of the diamond form a triangle-path. -/
theorem diamond_isTrianglePath :
    diamond.IsTrianglePath ![({0, 1, 2} : Finset (Fin 4)), {1, 2, 3}] :=
  isTrianglePath_pair (by decide) (by decide) (sharesOneEdge_iff.2 (by decide))

-- `{0, 1, 3}` is not a triangle of the diamond.
example : ¬ diamond.IsTrianglePath ![({0, 1, 3} : Finset (Fin 4))] := fun h => by
  have h0 := h.isNClique 0
  revert h0
  decide

-- Repeating a triangle is not allowed: consecutive triangles must share exactly one edge.
example : ¬ diamond.IsTrianglePath ![({0, 1, 2} : Finset (Fin 4)), {0, 1, 2}] := fun h => by
  have h01 := h.sharesOneEdge 0 1 rfl
  rw [sharesOneEdge_iff] at h01
  revert h01
  decide

-- In the complete graph on `Fin 4`, the triangles `{0, 1, 2}`, `{0, 1, 3}`, `{0, 2, 3}` share one
-- edge consecutively, but the first and the last share the edge `s(0, 2)`.
example : ¬ (⊤ : SimpleGraph (Fin 4)).IsTrianglePath
    ![({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}, {0, 2, 3}] := fun h =>
  h.sharesNoEdge 0 2 (by decide) s(0, 2) (isEdgeOn_mk.2 ⟨by decide, by decide, by decide⟩)
    (isEdgeOn_mk.2 ⟨by decide, by decide, by decide⟩)

-- The same triangles with consecutive pairs only do form a triangle-path.
example : (⊤ : SimpleGraph (Fin 4)).IsTrianglePath
    ![({0, 1, 2} : Finset (Fin 4)), {0, 1, 3}] :=
  isTrianglePath_pair (by decide) (by decide) (sharesOneEdge_iff.2 (by decide))

/-! ### `Subgraph.IsTriangularlyConnected` -/

/-- The union of the two triangles of the diamond is triangularly connected. -/
theorem diamond_sup_isTriangularlyConnected :
    ((⊤ : diamond.Subgraph).induce ((({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))) ⊔
      (⊤ : diamond.Subgraph).induce
        ((({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)))).IsTriangularlyConnected :=
  (Subgraph.isTriangularlyConnected_induce_of_isNClique (by decide)).sup
    (Subgraph.isTriangularlyConnected_induce_of_isNClique (by decide))
    (f := s(1, 2))
    (Subgraph.mem_edgeSet.2 ⟨by simp, by simp, Subgraph.top_adj.2 (by decide)⟩)
    (Subgraph.mem_edgeSet.2 ⟨by simp, by simp, Subgraph.top_adj.2 (by decide)⟩)

-- A single vertex is connected and has no edges.
example : (diamond.singletonSubgraph 0).IsTriangularlyConnected :=
  ⟨Subgraph.singletonSubgraph_connected, fun e he => by simp at he⟩

-- The empty subgraph is not connected.
example : ¬ (⊥ : diamond.Subgraph).IsTriangularlyConnected := fun h => by
  obtain ⟨v, hv⟩ := h.1.nonempty
  simp at hv

-- The path `0 - 1 - 2` is connected but has two edges and no triangle.
example : ¬ (⊤ : path3.Subgraph).IsTriangularlyConnected := by
  rintro ⟨-, h⟩
  obtain ⟨k, T, hT, -, -⟩ := h s(0, 1)
    (Subgraph.mem_edgeSet.2 (Subgraph.top_adj.2 (by decide))) s(1, 2)
    (Subgraph.mem_edgeSet.2 (Subgraph.top_adj.2 (by decide))) (by decide)
  have h0 := hT.isNClique 0
  have huniv : T 0 = Finset.univ := Finset.eq_univ_of_card _ (by rw [h0.card_eq]; rfl)
  have h02 := h0.isClique (by simp [huniv]) (by simp [huniv]) (by decide : (0 : Fin 3) ≠ 2)
  exact (by decide : ¬ path3.Adj 0 2) h02

/-- The only triangle of the bowtie meeting `{0, 1, 2}` in at least two vertices is
`{0, 1, 2}`. -/
theorem bowtie_triangle (t : Finset (Fin 5)) (ht : bowtie.IsNClique 3 t)
    (h2 : 2 ≤ (t ∩ {0, 1, 2}).card) : t = {0, 1, 2} := by
  revert t
  decide

-- The bowtie is connected, but the edges `s(0, 1)` and `s(3, 4)` lie on no common triangle-path.
example : ¬ (⊤ : bowtie.Subgraph).IsTriangularlyConnected := by
  rintro ⟨-, h⟩
  obtain ⟨k, T, hT, h0, hk⟩ := h s(0, 1)
    (Subgraph.mem_edgeSet.2 (Subgraph.top_adj.2 (by decide))) s(3, 4)
    (Subgraph.mem_edgeSet.2 (Subgraph.top_adj.2 (by decide))) (by decide)
  have hclique : ∀ i, bowtie.IsNClique 3 (T i) := fun i =>
    (hT.isNClique i).mono (Subgraph.spanningCoe_le _)
  obtain ⟨-, h0a, h0b⟩ := isEdgeOn_mk.1 h0
  have hT0 : T 0 = {0, 1, 2} := bowtie_triangle _ (hclique 0) (by
    calc 2 = ({0, 1} : Finset (Fin 5)).card := rfl
      _ ≤ (T 0 ∩ {0, 1, 2}).card := Finset.card_le_card (by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.2 ⟨h0a, by decide⟩
        · exact Finset.mem_inter.2 ⟨h0b, by decide⟩))
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · obtain ⟨-, h3, -⟩ := isEdgeOn_mk.1 hk
    have h3' : (3 : Fin 5) ∈ T 0 := h3
    rw [hT0] at h3'
    revert h3'
    decide
  · have h01 := hT.sharesOneEdge 0 ⟨1, by omega⟩ (by simp)
    rw [sharesOneEdge_iff, hT0] at h01
    have hT1 : T ⟨1, by omega⟩ = {0, 1, 2} :=
      bowtie_triangle _ (hclique _) (by rw [Finset.inter_comm, h01])
    rw [hT1] at h01
    revert h01
    decide

end MathlibExtTest.Combinatorics.SimpleGraph.TriangularlyConnected
