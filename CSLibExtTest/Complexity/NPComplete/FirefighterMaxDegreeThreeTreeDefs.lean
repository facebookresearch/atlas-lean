/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTreeDefs
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FirefighterInstance) :
    firefighterMaxDegreeThreeTreeDec (bitEncode i) = true ↔
      WellFormed i ∧ FirefighterFeasible i := by
  simp [firefighterMaxDegreeThreeTreeDec, bitDecode_bitEncode]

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

/-- Burning persists: a vertex burning at time `t` burns at every later time. -/
private theorem burning_mono {n : ℕ} (G : SimpleGraph (Fin n)) (r : Fin n) (d : List (Fin n))
    {t : ℕ} {v : Fin n} (h : Burning G r d t v) : ∀ k, Burning G r d (t + k) v
  | 0 => h
  | k + 1 => Or.inl (burning_mono G r d h k)

/-- A single vertex, the root `0`, and the bound `K`. -/
private abbrev single (K : ℕ) : FirefighterInstance := (1, [], 0, K)

/-- The path `0 - 1 - 2` with the fire starting at its middle `1`, and the bound `K`. -/
private abbrev line (K : ℕ) : FirefighterInstance := (3, [(0, 1), (1, 2)], 1, K)

open Classical in
/-- Only the root burns, and with no edge the fire is contained at once. -/
private theorem single_feasible : FirefighterFeasible (single 1) := by
  refine ⟨by decide, [], fun t ht => absurd ht (Nat.not_lt_zero _), fun u v _ h => ?_, ?_⟩
  · exact absurd ((adj_iff _ _ _).1 h).2 (by simp)
  · exact (Finset.card_filter_le _ _).trans (by simp)

open Classical in
/-- The single vertex is a tree. -/
private theorem single_wellFormed : WellFormed (single 1) := by
  have ht : (Graph (single 1)).IsTree := by
    have h : Graph (single 1) = SimpleGraph.pathGraph 1 := by
      ext u v
      rw [Subsingleton.elim u v]
      simp
    rw [h]
    exact SimpleGraph.isTree_pathGraph_add_one 0
  refine ⟨by decide, ht, fun v => ?_, by decide, by decide⟩
  have := (Graph (single 1)).degree_lt_card_verts v
  simp only [Fintype.card_fin] at this
  omega

/-- Each vertex of the path other than its middle leaves another leaf of the middle. -/
private theorem other_leaf : ∀ x : Fin 3, ¬ x = 1 → ∃ y : Fin 3, y ≠ x ∧ y ≠ 1 ∧ (y = 0 ∨ y =
    2) := by
  decide

open Classical in
/-- The defender protects one leaf of `1` per step, so the other leaf catches fire at time `1`:
at least two vertices burn, over the bound `1`. Without any defence the fire is not
contained. -/
private theorem line_infeasible : ¬ FirefighterFeasible (line 1) := by
  rintro ⟨h, d, hdef, hcont, hcard⟩
  have h10 : (Graph (line 1)).Adj 1 0 := (adj_iff _ _ _).2 (by decide)
  have h12 : (Graph (line 1)).Adj 1 2 := (adj_iff _ _ _).2 (by decide)
  rcases d with _ | ⟨x, d'⟩
  · rcases hcont ⟨1, h⟩ 0 rfl h10 with h0 | h0
    · change (0 : Fin 3) = 1 at h0
      exact absurd h0 (by decide)
    · simp at h0
  · have hx : ¬ x = 1 := hdef 0 (by simp)
    obtain ⟨y, hyx, hy1, hy⟩ := other_leaf x hx
    have hadj : (Graph (line 1)).Adj ⟨1, h⟩ y := by
      rcases hy with rfl | rfl
      · exact h10
      · exact h12
    have hy1b : Burning (Graph (line 1)) ⟨1, h⟩ (x :: d') 1 y :=
      Or.inr ⟨by simpa using hyx, ⟨1, h⟩, rfl, hadj⟩
    have hyb := burning_mono _ _ _ hy1b d'.length
    have hrb := burning_mono (Graph (line 1)) ⟨1, h⟩ (x :: d') (t := 0) rfl (d'.length + 1)
    rw [Nat.add_comm] at hyb
    rw [Nat.zero_add] at hrb
    have hne : (⟨1, h⟩ : Fin 3) ≠ y := fun e => hy1 (e.symm.trans rfl)
    refine absurd ((Finset.card_le_card (s := {⟨1, h⟩, y}) ?_).trans hcard) ?_
    · intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrb⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyb⟩
    · rw [Finset.card_pair hne]
      decide

/-- The decision problem accepts the encoding of `single 1`. -/
example : firefighterMaxDegreeThreeTreeDec (bitEncode (single 1)) = true := by
  simp [firefighterMaxDegreeThreeTreeDec, bitDecode_bitEncode, single_wellFormed, single_feasible]

open Classical in
/-- It rejects the encoding of the well-formed instance `line 1`. -/
example : WellFormed (line 1) ∧ firefighterMaxDegreeThreeTreeDec (bitEncode (line 1)) = false := by
  have ht : (Graph (line 1)).IsTree := by
    have h : Graph (line 1) = SimpleGraph.pathGraph 3 := by
      ext u v
      rw [Graph, adj_iff, SimpleGraph.pathGraph_adj]
      revert u v
      decide
    rw [h]
    exact SimpleGraph.isTree_pathGraph_add_one 2
  refine ⟨⟨by decide, ht, fun v => ?_, by decide, by decide⟩, ?_⟩
  · have := (Graph (line 1)).degree_lt_card_verts v
    simp only [Fintype.card_fin] at this
    omega
  · simp [firefighterMaxDegreeThreeTreeDec, bitDecode_bitEncode, line_infeasible]

/-- The root must be a vertex: with `r = 5` on one vertex there is no fire to fight, and the
feasibility predicate rejects the instance. -/
example : ¬ FirefighterFeasible (1, [], 5, 1) := by
  rintro ⟨h, -⟩
  exact absurd h (by decide)

open Classical in
/-- Malformed: two isolated vertices are not a tree. Only the root burns and the fire is
contained, so the feasibility predicate alone accepts the instance. -/
example : FirefighterFeasible (2, [], 0, 1) ∧ ¬ WellFormed ((2, [], 0, 1) :
    FirefighterInstance) := by
  refine ⟨⟨by decide, [], fun t ht => absurd ht (Nat.not_lt_zero _), fun u v _ h => ?_, ?_⟩, ?_⟩
  · exact absurd ((adj_iff _ _ _).1 h).2 (by simp)
  · refine le_trans (Finset.card_le_card (t := ({0} : Finset (Fin 2))) fun v hv => ?_) ?_
    · exact Finset.mem_singleton.mpr (Finset.mem_filter.mp hv).2
    · decide
  · rintro ⟨-, ht, -⟩
    obtain ⟨p⟩ := ht.1.preconnected (0 : Fin 2) 1
    obtain ⟨w, hw, -⟩ := first_adj p (by decide)
    exact absurd ((adj_iff _ _ _).1 hw).2 (by simp)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : firefighterMaxDegreeThreeTreeDec [true] = false := by
  have h : bitDecode (α := FirefighterInstance) [true] = none := rfl
  simp [firefighterMaxDegreeThreeTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.FirefighterMaxDegreeThreeTree
