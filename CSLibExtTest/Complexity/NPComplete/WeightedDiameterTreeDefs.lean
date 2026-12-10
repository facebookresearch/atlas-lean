/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeightedDiameterTreeDefs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.WeightedDiameterTree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open WeightedDiameter (WeightedDiameterInstance Graph WeightedDiameterFeasible)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : WeightedDiameterInstance) :
    weightedDiameterTreeDec (bitEncode i) = true ↔ WellFormed i ∧ WeightedDiameterFeasible i := by
  simp [weightedDiameterTreeDec, bitDecode_bitEncode]

/-- On one vertex the one-vertex path joins every pair of vertices, with length `0`. -/
private theorem nilPath (u v : Fin 1) :
    ∃ p : (WeightedDiameter.Graph ((1, [], [], 1) : WeightedDiameter.WeightedDiameterInstance)).Walk u v,
      p.IsPath ∧ WeightedDiameter.weightedLength ((1, [], [], 1) :
        WeightedDiameter.WeightedDiameterInstance) [] p ≤ 1 := by
  obtain rfl := Subsingleton.elim u v
  exact ⟨.nil, .nil, by simp [WeightedDiameter.weightedLength]⟩

/-- One vertex is a tree of diameter `0`. -/
example :
    weightedDiameterTreeDec (bitEncode ((1, [], [], 1) : WeightedDiameterInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold WeightedDiameter.WellFormed; decide, .of_subsingleton⟩, [],
    List.Perm.refl _, nilPath⟩

/-- On the single edge `0 - 1` of length `5`, every walk between distinct vertices has length
at least `5`. -/
private theorem five_le (K : ℕ) {u v : Fin 2} (huv : u ≠ v)
    (p : (WeightedDiameter.Graph ((2, [(0, 1)], [5], K) : WeightedDiameter.WeightedDiameterInstance)).Walk u v) :
    5 ≤ WeightedDiameter.weightedLength ((2, [(0, 1)], [5], K) :
      WeightedDiameter.WeightedDiameterInstance) [5] p := by
  have hne : p.darts ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [SimpleGraph.Walk.length_darts] at this
    exact huv (SimpleGraph.Walk.eq_of_length_eq_zero this)
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
  have hw : WeightedDiameter.edgeLength ((2, [(0, 1)], [5], K) :
      WeightedDiameter.WeightedDiameterInstance) [5] d.fst d.snd = 5 := by
    have hadj := d.adj
    revert hadj
    generalize d.fst = a
    generalize d.snd = b
    intro hadj
    fin_cases a <;> fin_cases b <;>
      simp_all [WeightedDiameter.Graph, Cslib.Complexity.Karp.edgeGraph, WeightedDiameter.edgeLength]
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun d :
    (WeightedDiameter.Graph ((2, [(0, 1)], [5], K) : WeightedDiameter.WeightedDiameterInstance)).Dart =>
      WeightedDiameter.edgeLength ((2, [(0, 1)], [5], K) :
        WeightedDiameter.WeightedDiameterInstance) [5] d.fst d.snd) hd)
  unfold WeightedDiameter.weightedLength
  omega

/-- The single edge `0 - 1` is a tree. -/
private theorem isTree_edge (K : ℕ) :
    (Graph ((2, [(0, 1)], [5], K) : WeightedDiameterInstance)).IsTree := by
  have hE : (Graph ((2, [(0, 1)], [5], K) : WeightedDiameterInstance)).edgeSet = {s(0, 1)} := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine SimpleGraph.isTree_iff_connected_and_card.2 ⟨⟨fun u v => ?_⟩, ?_⟩
  · fin_cases u <;> fin_cases v
    · rfl
    · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    · exact SimpleGraph.Adj.reachable (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
    · rfl
  · rw [Nat.card_coe_set_eq, hE, Set.ncard_singleton, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The only edge has length `5`, so the diameter is `5`, above the bound `1`. -/
example :
    WellFormed ((2, [(0, 1)], [5], 1) : WeightedDiameterInstance) ∧
      weightedDiameterTreeDec (bitEncode ((2, [(0, 1)], [5], 1) : WeightedDiameterInstance)) =
        false := by
  have hf : ¬ WeightedDiameterFeasible ((2, [(0, 1)], [5], 1) : WeightedDiameterInstance) := by
    rintro ⟨ℓ, hℓ, h⟩
    obtain rfl := List.perm_singleton.1 hℓ
    obtain ⟨p, -, hp⟩ := h 0 1
    exact absurd ((five_le 1 (by decide) p).trans hp) (by decide)
  exact ⟨⟨by unfold WeightedDiameter.WellFormed; decide, isTree_edge 1⟩,
    by simp [weightedDiameterTreeDec, bitDecode_bitEncode, hf]⟩

/-- Two vertices without an edge are malformed: the graph is not a tree. -/
example : ¬ WellFormed ((2, [], [], 1) : WeightedDiameterInstance) := by
  rintro ⟨-, h⟩
  have := h.connected.preconnected 0 1
  have hbot : Graph ((2, [], [], 1) : WeightedDiameterInstance) = ⊥ := by
    ext u v
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  rw [hbot, SimpleGraph.reachable_bot] at this
  exact absurd this (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : weightedDiameterTreeDec [true] = false := by
  have h : bitDecode (α := WeightedDiameterInstance) [true] = none := rfl
  simp [weightedDiameterTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.WeightedDiameterTree
