/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.TransitiveSubgraphDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.TransitiveSubgraph

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TransitiveSubgraphInstance) :
    transitiveSubgraphDec (bitEncode i) = true ↔ WellFormed i ∧ TransitiveSubgraphFeasible i := by
  simp [transitiveSubgraphDec, bitDecode_bitEncode]

/-- The arc set of a digraph on `Fin n`, as a set of pairs. -/
private abbrev arcSet {n : ℕ} (H : Digraph (Fin n)) : Set (Fin n × Fin n) := {a | H.Adj a.1 a.2}

/-- The single arc `0 → 1` with bound `K`. -/
private abbrev arc (K : ℕ) : TransitiveSubgraphInstance := (2, [(0, 1)], K)

/-- Adjacency in the graph of the single arc. -/
private theorem arc_adj (K : ℕ) (a b : Fin 2) : (Graph (arc K)).Adj a b ↔ a = 0 ∧ b = 1 := by
  change ((a : ℕ), (b : ℕ)) ∈ ([(0, 1)] : List (ℕ × ℕ)) ↔ _
  fin_cases a <;> fin_cases b <;> simp

/-- A single arc is transitive: no two arcs chain. -/
private theorem arc_trans (K : ℕ) : IsTrans (Fin 2) (Graph (arc K)).Adj :=
  ⟨fun a b c hab hbc => by
    rw [arc_adj] at hab hbc
    exact absurd (hab.2.symm.trans hbc.1) (by decide)⟩

/-- The single arc is its own transitive subgraph with one arc: accepted with `K = 1`. -/
example : transitiveSubgraphDec (bitEncode (arc 1)) = true := by
  have hw : WellFormed (arc 1) := by unfold WellFormed; decide
  have hf : TransitiveSubgraphFeasible (arc 1) := by
    refine ⟨Graph (arc 1), le_rfl, ?_, arc_trans 1⟩
    have hmem : ((0 : Fin 2), (1 : Fin 2)) ∈ arcSet (Graph (arc 1)) := (arc_adj 1 0 1).2 ⟨rfl, rfl⟩
    show 1 ≤ (arcSet (Graph (arc 1))).ncard
    exact Nat.one_le_iff_ne_zero.mpr fun h0 =>
      Set.eq_empty_iff_forall_notMem.mp ((Set.ncard_eq_zero (Set.toFinite _)).mp h0) _ hmem
  simp [transitiveSubgraphDec, bitDecode_bitEncode, hw, hf]

/-- The path `0 → 1 → 2` with bound `K`. -/
private abbrev p3 (K : ℕ) : TransitiveSubgraphInstance := (3, [(0, 1), (1, 2)], K)

/-- The arcs of the path are `0 → 1` and `1 → 2`. -/
private theorem p3_adj (K : ℕ) (a b : Fin 3) :
    (Graph (p3 K)).Adj a b ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) := by
  change ((a : ℕ), (b : ℕ)) ∈ ([(0, 1), (1, 2)] : List (ℕ × ℕ)) ↔ _
  fin_cases a <;> fin_cases b <;> simp

/-- A subgraph of the path with two arcs has both of them, and then transitivity needs the
missing arc `0 → 2`: the well-formed bound `2` is rejected. -/
example : WellFormed (p3 2) ∧ transitiveSubgraphDec (bitEncode (p3 2)) = false := by
  have h : ¬ TransitiveSubgraphFeasible (p3 2) := by
    rintro ⟨H, hle, hcard, htr⟩
    have hsub : ∀ a b, H.Adj a b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) :=
      fun a b h => (p3_adj 2 a b).1 (hle h)
    have keep : ∀ y z : Fin 3 × Fin 3, ¬ H.Adj y.1 y.2 →
        (∀ x ∈ arcSet H, x = y ∨ x = z) → False := by
      intro y z hy hall
      have hz : arcSet H ⊆ {z} := fun x hx => by
        rcases hall x hx with rfl | rfl
        · exact absurd hx hy
        · rfl
      have := (Set.ncard_le_ncard hz (Set.toFinite _)).trans (Set.ncard_singleton z).le
      change 2 ≤ (arcSet H).ncard at hcard
      omega
    have all : ∀ x ∈ arcSet H, x = ((0 : Fin 3), (1 : Fin 3)) ∨ x = ((1 : Fin 3), (2 : Fin 3)) :=
      fun x hx => by
        rcases hsub x.1 x.2 hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (Prod.ext h1 h2)
        · exact Or.inr (Prod.ext h1 h2)
    have h01 : H.Adj 0 1 := by
      by_contra hn
      exact keep (0, 1) (1, 2) hn all
    have h12 : H.Adj 1 2 := by
      by_contra hn
      exact keep (1, 2) (0, 1) hn fun x hx => (all x hx).symm
    have h02 := hle (htr.trans _ _ _ h01 h12)
    rw [p3_adj] at h02
    exact absurd h02 (by decide)
  exact ⟨by unfold WellFormed; decide, by simp [transitiveSubgraphDec, bitDecode_bitEncode, h]⟩

/-- The transitive triangle `0 → 1`, `1 → 2`, `0 → 2` is transitive, so all three arcs can be
kept. -/
example :
    TransitiveSubgraphFeasible ((3, [(0, 1), (1, 2), (0, 2)], 3) : TransitiveSubgraphInstance) := by
  have hadj : ∀ a b : Fin 3,
      (Graph ((3, [(0, 1), (1, 2), (0, 2)], 3) : TransitiveSubgraphInstance)).Adj a b ↔ a < b := by
    intro a b
    change ((a : ℕ), (b : ℕ)) ∈ ([(0, 1), (1, 2), (0, 2)] : List (ℕ × ℕ)) ↔ _
    fin_cases a <;> fin_cases b <;> decide
  refine ⟨_, le_rfl, ?_, ⟨fun a b c hab hbc => (hadj a c).2 (((hadj a b).1 hab).trans
    ((hadj b c).1 hbc))⟩⟩
  have hset : arcSet (Graph ((3, [(0, 1), (1, 2), (0, 2)], 3) : TransitiveSubgraphInstance)) =
      {(0, 1), (1, 2), (0, 2)} := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, hadj, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
    fin_cases a <;> fin_cases b <;> decide
  show 3 ≤ (arcSet (Graph ((3, [(0, 1), (1, 2), (0, 2)], 3) : TransitiveSubgraphInstance))).ncard
  rw [hset, Set.ncard_eq_toFinset_card']
  decide

/-- The bound must be positive: the empty subgraph keeps `0` arcs and is transitive, but `K = 0`
is malformed. -/
example : TransitiveSubgraphFeasible (arc 0) ∧ ¬ WellFormed (arc 0) :=
  ⟨⟨⊥, bot_le, Nat.zero_le _, ⟨fun _ _ _ h => h.elim⟩⟩, by unfold WellFormed; decide⟩

/-- The bound may not exceed the number of arcs. -/
example : ¬ WellFormed (arc 2) := by unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : transitiveSubgraphDec [true] = false := by
  have h : bitDecode (α := TransitiveSubgraphInstance) [true] = none := rfl
  simp [transitiveSubgraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.TransitiveSubgraph
