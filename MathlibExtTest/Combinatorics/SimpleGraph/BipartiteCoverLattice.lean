/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.SimpleGraph.BipartiteCoverLattice
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset

open SimpleGraph SimpleGraph.CoverLattice MathlibExt.Combinatorics.Matching

private abbrev I := Fin 6
private abbrev V := I ⊕ I
private abbrev l := @Sum.inl I I
private abbrev r := @Sum.inr I I
private def cross (rel : I → I → Prop) : V → V → Prop
  | .inl i, .inr j | .inr j, .inl i => rel i j
  | _, _ => False
private def diag (i j : I) := i = j ∧ i ≠ 5
private def edges (i j : I) := diag i j ∨ (i = 5 ∧ j = 0) ∨ (i = 1 ∧ j = 5) ∨
  (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) ∨ (i = 3 ∧ j = 4)
private def G : SimpleGraph V where
  Adj := cross edges
  symm := ⟨by rintro (_|_) (_|_) <;> exact id⟩
  loopless := ⟨by rintro (_|_) <;> exact id⟩
private def left : Set V := {v | v.isLeft}
private def M : G.Subgraph where
  verts := {v | v.elim (· ≠ 5) (· ≠ 5)}
  Adj := cross diag
  adj_sub := by rintro (i|i) (j|j) h <;> first | exact h.elim | exact Or.inl h
  edge_vert := by rintro (i|i) (j|j) h <;> first | exact h.elim | exact h.2 | exact h.1 ▸ h.2
  symm := ⟨by rintro (_|_) (_|_) <;> exact id⟩
private def baseC : Finset V := {r 0, l 1, r 2, r 3, r 4}
private def middleC : Finset V := {r 0, l 1, l 2, l 3, r 4}
private def lastC : Finset V := {r 0, l 1, l 2, l 3, l 4}

private lemma bip : G.IsBipartiteWith left leftᶜ where
  disjoint := disjoint_compl_right
  mem_of_adj := by rintro (_|_) (_|_) h <;> simp_all [G, left, cross]
private lemma match' : M.IsMatching := by
  rintro (i|i) hi
  · exact ⟨r i, ⟨rfl, hi⟩, by rintro (j|j) h; exacts [h.elim, congrArg r (Eq.symm h.1)]⟩
  · exact ⟨l i, ⟨rfl, hi⟩, by rintro (j|j) h; exacts [congrArg l h.1, h.elim]⟩

private instance : DecidableRel G.Adj := by
  rintro (i|i) (j|j) <;> dsimp [G, cross, edges, diag] <;> infer_instance
private instance : DecidableRel M.Adj := by
  rintro (i|i) (j|j) <;> dsimp [M, cross, diag] <;> infer_instance
private instance : DecidablePred (· ∈ M.verts) := by rintro (i|i) <;> dsimp [M] <;> infer_instance

private lemma certified : IsMaximumMatching G M ∧ G.vertexCoverNum = 5 := by
  have cover : G.IsVertexCover (baseC : Set V) := by
    intro x y; exact (by decide +kernel : ∀ x y : V, G.Adj x y → x ∈ baseC ∨ y ∈ baseC) x y
  have cert := tight_certificate match' cover
  have t := cert.1.mpr ⟨by intro x; exact (by decide +kernel : ∀ x : V, x ∈ baseC → x ∈ M.verts) x,
    by exact (by decide +kernel : ∀ x y : V, M.Adj x y → x ∈ baseC → y ∉ baseC)⟩
  have h := cert.2 t
  exact ⟨h.1, h.2.symm.trans (by rw [Set.encard_coe_eq_coe_finsetCard]; decide +kernel)⟩

-- Exhaust the possible left choices, not the subsets of the twelve-vertex graph.
-- A minimum cover omitting a left vertex has to include each of its neighbors.
-- Conversely extra right vertices would be redundant.
private instance : DecidableRel edges := fun i j => by unfold edges diag; infer_instance
private def assemble (A : Finset I) : Finset V :=
  (Finset.univ.filter (fun i => i ∉ A)).image l ∪
    (Finset.univ.filter (fun j => ∃ i ∈ A, edges i j)).image r
private lemma table : ∀ A : Finset I, (assemble A).card = 5 ↔
    assemble A = baseC ∨ assemble A = middleC ∨ assemble A = lastC := by decide +kernel

private lemma cover_table (C : Finset V) :
    (G.IsVertexCover (C : Set V) ∧ (C : Set V).encard = G.vertexCoverNum) ↔
    C = baseC ∨ C = middleC ∨ C = lastC := by
  constructor
  · intro min
    let A := Finset.univ.filter (fun i => l i ∉ C)
    have eq := ((hall_witness_iff bip (C : Set V)).mp min).1
    have same : assemble A = C := by
      ext z; rw [show (z ∈ C) = (z ∈ (C : Set V)) from rfl, eq]; cases z with
      | inl i => simp [assemble, A, left, G, cross, l, r]
      | inr j => simp [assemble, A, left, G, cross, l, r]
    rw [← same]; apply (table A).mp
    have size := min.2; rw [certified.2, Set.encard_coe_eq_coe_finsetCard] at size
    rw [same]; exact_mod_cast size
  · rintro (rfl|rfl|rfl) <;> constructor
    all_goals first | rw [certified.2, Set.encard_coe_eq_coe_finsetCard]; decide +kernel
                    | intro x y; revert x y; decide +kernel

-- In left-reversed coordinates, moving the block {l 2, l 3, r 2, r 3} in forces
-- the block {l 4, r 4} in. Each of l 2 in and l 4 out is possible alone, not jointly.
example : ¬∃ C, G.IsVertexCover C ∧ C.encard = G.vertexCoverNum ∧
    ({l 2} : Set V) ⊆ flip left C ∧ Disjoint (flip left C) {l 4} := by
  rw [constrained_minimum_iff bip certified.1]; rintro ⟨_, _, no⟩
  apply no _ rfl _ rfl
  exact
    ((Relation.ReflTransGen.single (show arc left M (l 2) (r 3) from .inl ⟨rfl, by decide⟩)).tail
    (show arc left M (r 3) (l 3) from .inr ⟨by simp [left], by decide⟩)).trans
    ((Relation.ReflTransGen.single (show arc left M (l 3) (r 4) from .inl ⟨rfl, by decide⟩)).tail
      (show arc left M (r 4) (l 4) from .inr ⟨by simp [left], by decide⟩))

-- The two constrained choices above can each be made by a minimum cover.
example : (∃ C, G.IsVertexCover C ∧ C.encard = G.vertexCoverNum ∧ l 2 ∈ flip left C) ∧
    (∃ C, G.IsVertexCover C ∧ C.encard = G.vertexCoverNum ∧ l 4 ∉ flip left C) := by
  have a := (cover_table baseC).mpr (.inl rfl)
  have b := (cover_table lastC).mpr (.inr (.inr rfl))
  exact ⟨⟨_, a.1, a.2, by simp [CoverLattice.flip, Set.mem_symmDiff, left, baseC, l, r]⟩,
    ⟨_, b.1, b.2, by simp [CoverLattice.flip, Set.mem_symmDiff, left, lastC, l, r]⟩⟩

-- The chain on three elements has four lower sets, hence four different minimum covers.
example : Nat.card (Cover (orderGraph (Fin 3)) (Set.range (@Sum.inl (Fin 3) (Fin 3)))) = 4 := by
  classical
  let f (I : LowerSet (Fin 3)) : Finset (Fin 3) := (I : Set (Fin 3)).toFinset
  let good (A : Finset (Fin 3)) := ∀ i ∈ A, ∀ j ≤ i, j ∈ A
  let e : LowerSet (Fin 3) ≃ {A : Finset (Fin 3) // good A} := {
    toFun I := ⟨f I, by simpa [f, good] using (show ∀ i ∈ I, ∀ j ≤ i, j ∈ I from
      fun _ hi _ le => I.lower le hi)⟩
    invFun A := ⟨(A.val : Set (Fin 3)), by intro i j le hi; exact A.prop i hi j le⟩
    left_inv I := by apply SetLike.ext; simp [f]
    right_inv A := by apply Subtype.ext; ext i; simp only [f, Set.mem_toFinset]; rfl }
  rw [← Nat.card_congr (orderGraphEquiv (Fin 3)).toEquiv, Nat.card_congr e]
  have sz : Nat.card {A : Finset (Fin 3) // ∀ i ∈ A, ∀ j ≤ i, j ∈ A} = 4 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide +kernel
  exact sz

-- Isolates do not create free binary choices: the unique minimum cover of an
-- edgeless graph is empty, regardless of which side contains each isolate.
example : ∃! C : Set Bool, (⊥ : SimpleGraph Bool).IsVertexCover C ∧
    C.encard = (⊥ : SimpleGraph Bool).vertexCoverNum := by
  simp only [isVertexCover_bot, vertexCoverNum_bot, true_and, Set.encard_eq_zero]
  exact ⟨∅, rfl, fun _ => id⟩
