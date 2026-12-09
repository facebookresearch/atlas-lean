/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedDDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedD

open DegreeBoundedConnectedSubgraph
  (DegreeBoundedConnectedSubgraphInstance DegreeBoundedConnectedSubgraphFeasible)
open Cslib.Complexity.Karp (edgeGraph)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (d : ℕ) (i : DegreeBoundedConnectedSubgraphInstance) :
    degreeBoundedConnectedSubgraphFixedDDec d (bitEncode i) = true ↔
      WellFormed d i ∧ DegreeBoundedConnectedSubgraphFeasible i := by
  simp [degreeBoundedConnectedSubgraphFixedDDec, bitDecode_bitEncode]

/-- The path `0 — 1 — 2`, degree bound `d`, edge bound `2`. -/
private abbrev path (d : ℕ) : DegreeBoundedConnectedSubgraphInstance :=
  (3, [(0, 1), (1, 2)], d, 2)

/-- The path is connected. -/
private theorem path_connected : (edgeGraph 3 [(0, 1), (1, 2)]).Connected := by
  have h01 : (edgeGraph 3 [(0, 1), (1, 2)]).Adj 0 1 := by simp [edgeGraph]
  have h12 : (edgeGraph 3 [(0, 1), (1, 2)]).Adj 1 2 := by simp [edgeGraph]
  have r : ∀ v, (edgeGraph 3 [(0, 1), (1, 2)]).Reachable 0 v := by
    intro v
    fin_cases v
    · exact .refl _
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact ⟨fun u v => (r u).symm.trans (r v)⟩

/-- On three vertices every degree is below `3`. -/
private theorem path_degree_le (v : Fin 3)
    (inst : Fintype ((edgeGraph 3 [(0, 1), (1, 2)]).neighborSet v)) :
    (edgeGraph 3 [(0, 1), (1, 2)]).degree v ≤ 2 := by
  rw [← SimpleGraph.card_neighborSet_eq_degree]
  have := Fintype.card_subtype_lt (p := fun x => x ∈ (edgeGraph 3 [(0, 1), (1, 2)]).neighborSet v)
    (x := v) (by simp)
  simp only [Fintype.card_fin] at this
  have e : Fintype.card ((edgeGraph 3 [(0, 1), (1, 2)]).neighborSet v) =
      Fintype.card {x // x ∈ (edgeGraph 3 [(0, 1), (1, 2)]).neighborSet v} :=
    Fintype.card_congr (Equiv.refl _)
  omega

/-- With degree bound `2` both path edges form a connected subgraph. -/
private theorem path_feasible : DegreeBoundedConnectedSubgraphFeasible (path 2) :=
  ⟨[(0, 1), (1, 2)], List.Sublist.refl _, le_rfl, path_connected, fun v => path_degree_le v _⟩

/-- The path with degree bound `d ≤ 3` is a well-formed instance of the parent. -/
private theorem path_parent (d : ℕ) (hd : d ≤ 3) :
    DegreeBoundedConnectedSubgraph.WellFormed (path d) :=
  ⟨by dsimp only; decide, hd, by dsimp only; decide, by dsimp only; decide⟩

/-- For the fixed bound `d = 2` the decision problem accepts the path with degree bound `2`. -/
example : degreeBoundedConnectedSubgraphFixedDDec 2 (bitEncode (path 2)) = true := by
  have hw : WellFormed 2 (path 2) := ⟨path_parent 2 (by decide), rfl⟩
  simp [degreeBoundedConnectedSubgraphFixedDDec, bitDecode_bitEncode, hw, path_feasible]

/-- For the fixed bound `d = 1` it rejects the path with degree bound `1`: both edges are
forced, and the middle vertex has two neighbors. -/
example : WellFormed 1 (path 1) ∧
    degreeBoundedConnectedSubgraphFixedDDec 1 (bitEncode (path 1)) = false := by
  classical
  have hf : ¬ DegreeBoundedConnectedSubgraphFeasible (path 1) := by
    rintro ⟨es, hsub, hlen, -, hdeg⟩
    have : es = [(0, 1), (1, 2)] := hsub.eq_of_length (le_antisymm hsub.length_le hlen)
    subst this
    have hinj : Function.Injective fun j : Fin 2 =>
        (⟨if j = 0 then 0 else 2, by fin_cases j <;> simp [edgeGraph]⟩ :
          (edgeGraph 3 [(0, 1), (1, 2)]).neighborSet 1) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    have h2 := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin, SimpleGraph.card_neighborSet_eq_degree] at h2
    have h1 : (edgeGraph 3 [(0, 1), (1, 2)]).degree 1 ≤ 1 := by convert hdeg 1
    omega
  exact ⟨⟨path_parent 1 (by decide), rfl⟩,
    by simp [degreeBoundedConnectedSubgraphFixedDDec, bitDecode_bitEncode, hf]⟩

/-- Malformed but feasible: for the fixed bound `d = 1` an instance carrying the degree bound
`2` is a well-formed and feasible parent instance, rejected only because its bound is not `1`. -/
example : DegreeBoundedConnectedSubgraph.WellFormed (path 2) ∧
    DegreeBoundedConnectedSubgraphFeasible (path 2) ∧ ¬ WellFormed 1 (path 2) ∧
    degreeBoundedConnectedSubgraphFixedDDec 1 (bitEncode (path 2)) = false := by
  have hw : ¬ WellFormed 1 (path 2) := fun h => absurd h.2 (by decide)
  exact ⟨path_parent 2 (by decide), path_feasible, hw,
    by simp [degreeBoundedConnectedSubgraphFixedDDec, bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example (d : ℕ) : degreeBoundedConnectedSubgraphFixedDDec d [true] = false := by
  have h : bitDecode (α := DegreeBoundedConnectedSubgraphInstance) [true] = none := rfl
  simp [degreeBoundedConnectedSubgraphFixedDDec, h]

end MetaMathlibExt.Complexity.NPComplete.DegreeBoundedConnectedSubgraphFixedD
