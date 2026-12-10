/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ConnectedTransitiveSubgraphDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ConnectedTransitiveSubgraph

open TransitiveSubgraph
  (TransitiveSubgraphInstance Graph WellFormed TransitiveSubgraphFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : TransitiveSubgraphInstance) :
    connectedTransitiveSubgraphDec (bitEncode i) = true ↔
      WellFormed i ∧ ConnectedTransitiveSubgraphFeasible i := by
  simp [connectedTransitiveSubgraphDec, bitDecode_bitEncode]

/-- The single arc `0 → 1` is a transitive, connected subgraph with one arc. -/
private theorem arc_feasible : ConnectedTransitiveSubgraphFeasible (2, [(0, 1)], 1) := by
  refine ⟨Graph (2, [(0, 1)], 1), le_rfl, ?_, ⟨fun a b c hab hbc => ?_⟩, ?_⟩
  · have hs : {a : Fin 2 × Fin 2 | ((a.1 : ℕ), (a.2 : ℕ)) ∈ [((0 : ℕ), (1 : ℕ))]} = {(0, 1)} := by
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp
    show 1 ≤ ({a : Fin 2 × Fin 2 | ((a.1 : ℕ), (a.2 : ℕ)) ∈ [((0 : ℕ), (1 : ℕ))]}).ncard
    rw [hs, Set.ncard_singleton]
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [Graph]
  · refine ⟨fun u v => ?_⟩
    have h : (Graph (2, [(0, 1)], 1)).toSimpleGraphInclusive.Adj 0 1 := by
      simp [Digraph.toSimpleGraphInclusive, Graph]
    fin_cases u <;> fin_cases v
    · exact .refl _
    · exact h.reachable
    · exact h.symm.reachable
    · exact .refl _

/-- The decision problem accepts the arc with bound `1`. -/
example : connectedTransitiveSubgraphDec
    (bitEncode ((2, [(0, 1)], 1) : TransitiveSubgraphInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 1) : TransitiveSubgraphInstance) := by
    unfold WellFormed; decide
  simp [connectedTransitiveSubgraphDec, bitDecode_bitEncode, hw, arc_feasible]

/-- The chain `0 → 1 → 2` with bound `2` needs both arcs, which a transitive subgraph would
have to close with the missing arc `0 → 2`. -/
private theorem chain_infeasible :
    ¬ ConnectedTransitiveSubgraphFeasible (3, [(0, 1), (1, 2)], 2) := by
  rintro ⟨H, hH, hcard, htrans, -⟩
  have hsub : {a : Fin 3 × Fin 3 | H.Adj a.1 a.2} ⊆ {(0, 1), (1, 2)} := by
    rintro ⟨a, b⟩ h
    have := hH h
    fin_cases a <;> fin_cases b <;> simp_all [Graph]
  have hfin : ({(0, 1), (1, 2)} : Set (Fin 3 × Fin 3)).ncard = 2 :=
    Set.ncard_pair (by decide)
  have heq := Set.eq_of_subset_of_ncard_le hsub (hfin.trans_le hcard)
  have h01 : H.Adj 0 1 := by
    have : ((0, 1) : Fin 3 × Fin 3) ∈ {a : Fin 3 × Fin 3 | H.Adj a.1 a.2} := heq ▸ by simp
    exact this
  have h12 : H.Adj 1 2 := by
    have : ((1, 2) : Fin 3 × Fin 3) ∈ {a : Fin 3 × Fin 3 | H.Adj a.1 a.2} := heq ▸ by simp
    exact this
  have := hH (htrans.trans _ _ _ h01 h12)
  simp [Graph] at this

/-- It rejects the well-formed chain with bound `2`. -/
example : WellFormed ((3, [(0, 1), (1, 2)], 2) : TransitiveSubgraphInstance) ∧
    connectedTransitiveSubgraphDec
      (bitEncode ((3, [(0, 1), (1, 2)], 2) : TransitiveSubgraphInstance)) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [connectedTransitiveSubgraphDec, bitDecode_bitEncode, chain_infeasible]⟩

/-- Connectivity is required of all vertices: on three vertices the arc `0 → 1` is a
transitive subgraph with one arc, but vertex `2` stays isolated. -/
example : TransitiveSubgraphFeasible (3, [(0, 1)], 1) ∧
    ¬ ConnectedTransitiveSubgraphFeasible (3, [(0, 1)], 1) := by
  refine ⟨⟨Graph (3, [(0, 1)], 1), le_rfl, ?_, ⟨fun a b c hab hbc => ?_⟩⟩, ?_⟩
  · have hs : {a : Fin 3 × Fin 3 | ((a.1 : ℕ), (a.2 : ℕ)) ∈ [((0 : ℕ), (1 : ℕ))]} = {(0, 1)} := by
      ext ⟨a, b⟩
      fin_cases a <;> fin_cases b <;> simp
    show 1 ≤ ({a : Fin 3 × Fin 3 | ((a.1 : ℕ), (a.2 : ℕ)) ∈ [((0 : ℕ), (1 : ℕ))]}).ncard
    rw [hs, Set.ncard_singleton]
  · fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [Graph]
  · rintro ⟨H, hH, -, -, hconn⟩
    have stay : ∀ {u v : Fin 3} (p : H.toSimpleGraphInclusive.Walk u v), u = 2 → v = 2 := by
      intro u v p
      induction p with
      | nil => exact id
      | cons h _ ih =>
        rintro rfl
        simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj] at h
        rcases h.2 with h | h <;> have := hH h <;> revert this <;> simp_all [Graph]
    obtain ⟨p⟩ := hconn.preconnected 2 0
    exact absurd (stay p rfl) (by decide)

/-- Malformed but feasible: the bound `0` is not positive, though the arc meets it; the
decision problem rejects the instance only through `WellFormed`. -/
example : ConnectedTransitiveSubgraphFeasible (2, [(0, 1)], 0) ∧ connectedTransitiveSubgraphDec
    (bitEncode ((2, [(0, 1)], 0) : TransitiveSubgraphInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 0) : TransitiveSubgraphInstance) :=
    fun h => absurd h.2.1 (by decide)
  obtain ⟨H, hH, -, ht, hc⟩ := arc_feasible
  exact ⟨⟨H, hH, Nat.zero_le _, ht, hc⟩,
    by simp [connectedTransitiveSubgraphDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : connectedTransitiveSubgraphDec [true] = false := by
  have h : bitDecode (α := TransitiveSubgraphInstance) [true] = none := rfl
  simp [connectedTransitiveSubgraphDec, h]

end MetaMathlibExt.Complexity.NPComplete.ConnectedTransitiveSubgraph
