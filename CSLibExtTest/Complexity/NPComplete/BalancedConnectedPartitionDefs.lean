/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BalancedConnectedPartitionDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.BalancedConnectedPartition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BalancedConnectedPartitionInstance) :
    balancedConnectedPartitionDec (bitEncode i) = true ↔
      WellFormed i ∧ BalancedConnectedPartitionFeasible i := by
  simp [balancedConnectedPartitionDec, bitDecode_bitEncode]

/-- The single edge `0 - 1`, weights `1` and `1`, bound `K`. -/
private abbrev edge (K : ℕ) : BalancedConnectedPartitionInstance := (2, [(0, 1)], [1, 1], K)

/-- The graph of `edge K` is the complete graph on two vertices. -/
private theorem edge_graph (K : ℕ) : Graph (edge K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- A set of vertices with one element induces a connected subgraph. -/
private theorem induce_singleton_connected {n : ℕ} (G : SimpleGraph (Fin n)) (a : Fin n) :
    (G.induce ((({a} : Finset (Fin n)) : Set (Fin n)))).Connected := by
  have : Nonempty ↥((({a} : Finset (Fin n)) : Set (Fin n))) := ⟨⟨a, by simp⟩⟩
  exact ⟨fun u v => by
    rw [show u = v from Subtype.ext (by have := u.2; have := v.2; simp_all)]⟩

/-- On two vertices, the complement of `{0}` is `{1}`. -/
private theorem compl_zero : ({0}ᶜ : Finset (Fin 2)) = {1} := by decide

/-- `{0}` and `{1}` are both connected and each weighs `1`. -/
private theorem split_feasible (i : BalancedConnectedPartitionInstance) (hn : i.1 = 2)
    (hK : i.2.2.2 ≤ 1) (hw : i.2.2.1 = [1, 1]) : BalancedConnectedPartitionFeasible i := by
  obtain ⟨n, es, ws, K⟩ := i
  dsimp only at hn hK hw
  subst hn hw
  refine ⟨{0}, by simp, by rw [compl_zero]; simp, induce_singleton_connected _ _, ?_, ?_⟩
  · rw [compl_zero]
    exact induce_singleton_connected _ _
  · rw [compl_zero]
    simpa [weight] using hK

/-- The decision problem accepts the encoding of `edge 1`. -/
example : balancedConnectedPartitionDec (bitEncode (edge 1)) = true := by
  have hw : WellFormed (edge 1) :=
    ⟨by decide, by rw [edge_graph]; exact SimpleGraph.connected_top, rfl, by decide⟩
  simp [balancedConnectedPartitionDec, bitDecode_bitEncode, hw,
    split_feasible (edge 1) rfl le_rfl rfl]

/-- With bound `2` the edge is rejected: each side of a partition into two nonempty sets is a
single vertex of weight `1`. -/
example : WellFormed (edge 2) ∧ balancedConnectedPartitionDec (bitEncode (edge 2)) = false := by
  have hf : ¬ BalancedConnectedPartitionFeasible (edge 2) := by
    rintro ⟨S, hS, hSc, -, -, hmin⟩
    have key : ∀ S : Finset (Fin 2), S.Nonempty → Sᶜ.Nonempty →
        ¬ 2 ≤ min (∑ v ∈ S, weight (edge 2) v) (∑ v ∈ Sᶜ, weight (edge 2) v) := by
      decide
    exact key S hS hSc hmin
  exact ⟨⟨by decide, by rw [edge_graph]; exact SimpleGraph.connected_top, rfl, by decide⟩, by
    simp [balancedConnectedPartitionDec, bitDecode_bitEncode, hf]⟩

/-- Weights default to `0` past the list (`getD`): a vertex without a listed weight weighs `0`. -/
example : weight ((2, [(0, 1)], [1], 1) : BalancedConnectedPartitionInstance) 1 = 0 := by decide

/-- Malformed: two vertices without an edge, so the graph is disconnected. Each vertex alone is
connected, so the feasibility predicate alone accepts the instance; `WellFormed` rejects it. -/
example : BalancedConnectedPartitionFeasible
      ((2, [], [1, 1], 1) : BalancedConnectedPartitionInstance) ∧
    balancedConnectedPartitionDec
      (bitEncode ((2, [], [1, 1], 1) : BalancedConnectedPartitionInstance)) = false := by
  have hw : ¬ WellFormed ((2, [], [1, 1], 1) : BalancedConnectedPartitionInstance) := by
    rintro ⟨-, hc, -⟩
    obtain ⟨w⟩ := hc.preconnected 0 1
    cases w with
    | cons h _ => simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h
  exact ⟨split_feasible _ rfl le_rfl rfl, by
    simp [balancedConnectedPartitionDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: one weight for two vertices, and the bound `0`. -/
example : ¬ WellFormed ((2, [(0, 1)], [1], 1) : BalancedConnectedPartitionInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], [1, 1], 0) : BalancedConnectedPartitionInstance) :=
  ⟨fun h => absurd h.2.2.1 (by decide), fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : balancedConnectedPartitionDec [true] = false := by
  have h : bitDecode (α := BalancedConnectedPartitionInstance) [true] = none := rfl
  simp [balancedConnectedPartitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.BalancedConnectedPartition
