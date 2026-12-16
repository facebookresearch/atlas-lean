/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeightedRadiusTreesDefs
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.WeightedRadiusTrees

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.WeightedDiameter
  (WeightedDiameterInstance Graph weightedLength)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : WeightedDiameterInstance) :
    weightedRadiusTreesDec (bitEncode i) = true ↔ WellFormed i ∧ WeightedRadiusFeasible i := by
  simp [weightedRadiusTreesDec, bitDecode_bitEncode]

/-- On one vertex the one-vertex path joins every pair of vertices, with length `0`. -/
private theorem nilPath (u v : Fin 1) :
    ∃ p : (WeightedDiameter.Graph ((1, [], [], 1) : WeightedDiameter.WeightedDiameterInstance)).Walk u v,
      p.IsPath ∧ WeightedDiameter.weightedLength ((1, [], [], 1) :
        WeightedDiameter.WeightedDiameterInstance) [] p ≤ 1 := by
  obtain rfl := Subsingleton.elim u v
  exact ⟨.nil, .nil, by simp [WeightedDiameter.weightedLength]⟩

/-- One vertex is a tree of radius `0`. -/
example :
    weightedRadiusTreesDec (bitEncode ((1, [], [], 1) : WeightedDiameterInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold WeightedDiameter.WellFormed; decide, .of_subsingleton⟩, [],
    List.Perm.refl _, 0, nilPath 0⟩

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

/-- From either centre, the other vertex is at distance `5`, above the bound `1`. -/
example :
    WellFormed ((2, [(0, 1)], [5], 1) : WeightedDiameterInstance) ∧
      weightedRadiusTreesDec (bitEncode ((2, [(0, 1)], [5], 1) : WeightedDiameterInstance)) =
        false := by
  have hf : ¬ WeightedRadiusFeasible ((2, [(0, 1)], [5], 1) : WeightedDiameterInstance) := by
    rintro ⟨ℓ, hℓ, c, h⟩
    obtain rfl := List.perm_singleton.1 hℓ
    have hc : c ≠ (if c = 0 then 1 else 0) := by fin_cases c <;> decide
    obtain ⟨p, -, hp⟩ := h (if c = 0 then 1 else 0)
    exact absurd ((five_le 1 hc p).trans hp) (by decide)
  exact ⟨⟨by unfold WeightedDiameter.WellFormed; decide, isTree_edge 1⟩,
    by simp [weightedRadiusTreesDec, bitDecode_bitEncode, hf]⟩

/-- More lengths than edges are malformed. -/
example : ¬ WellFormed ((1, [], [3], 1) : WeightedDiameterInstance) :=
  fun h => absurd h.1 (by unfold WeightedDiameter.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : weightedRadiusTreesDec [true] = false := by
  have h : bitDecode (α := WeightedDiameterInstance) [true] = none := rfl
  simp [weightedRadiusTreesDec, h]

end MetaMathlibExt.Complexity.NPComplete.WeightedRadiusTrees
