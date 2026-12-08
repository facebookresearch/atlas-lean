/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.WeightedIndependentSetK14DiamondFreeDefs
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.WeightedIndependentSetK14DiamondFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : WeightedIndependentSetInstance) :
    weightedIndependentSetK14DiamondFreeDec (bitEncode i) = true ↔
      WellFormed i ∧ WeightedIndependentSetFeasible i := by
  simp [weightedIndependentSetK14DiamondFreeDec, bitDecode_bitEncode]

/-- The edge `0 - 1` with weights `1, 2` and bound `k`. -/
private abbrev edge (k : ℕ) : WeightedIndependentSetInstance := (2, [(0, 1)], [1, 2], k)

/-- The star `K_{1,4}` with centre `0`, unit weights, bound `4`. -/
private abbrev star : WeightedIndependentSetInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4)], [1, 1, 1, 1, 1], 4)

/-- The diamond (`K₄` without the edge `{0, 1}`), unit weights, bound `2`. -/
private abbrev diamondI : WeightedIndependentSetInstance :=
  (4, [(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], [1, 1, 1, 1], 2)

/-- A pattern with more vertices than the graph is not an induced subgraph of it. -/
private theorem not_indContained_of_card {W : Type} [Fintype W] {m : ℕ} (H : SimpleGraph W)
    (G : SimpleGraph (Fin m)) (h : m < Fintype.card W) : ¬ H.IsIndContained G := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- Weights are read from the list by position, with `0` past its end. -/
example : weight (edge 3) 1 = 2 ∧
    weight ((2, [(0, 1)], [7], 0) : WeightedIndependentSetInstance) 1 = 0 := by decide

/-- The edge is well formed: too few vertices for `K_{1,4}` or the diamond. -/
private theorem edge_wellFormed (k : ℕ) : WellFormed (edge k) :=
  ⟨(by decide : (edge 0).2.1.Nodup ∧ ∀ e ∈ (edge 0).2.1, e.1 < 2 ∧ e.2 < 2 ∧ e.1 ≠ e.2 ∧
      (e.2, e.1) ∉ (edge 0).2.1), rfl, not_indContained_of_card _ _ (by simp),
    not_indContained_of_card _ _ (by simp)⟩

/-- The set `{1}` is independent with weight `2`; the decision problem accepts the edge with
bound `2`. -/
example : weightedIndependentSetK14DiamondFreeDec (bitEncode (edge 2)) = true := by
  have hf : WeightedIndependentSetFeasible (edge 2) :=
    ⟨{1}, by simp, by decide⟩
  simp [weightedIndependentSetK14DiamondFreeDec, bitDecode_bitEncode, edge_wellFormed, hf]

/-- An independent set of the edge holds at most one of its vertices, so it weighs at most `2`. -/
private theorem edge_infeasible : ¬ WeightedIndependentSetFeasible (edge 3) := by
  rintro ⟨s, hs, hk⟩
  have hadj : (Graph (edge 3)).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have hno : 0 ∈ s → 1 ∈ s → False := fun h0 h1 => hs h0 h1 (by decide) hadj
  have key : ∀ t : Finset (Fin 2), (0 ∈ t → 1 ∈ t → False) →
      3 ≤ ∑ v ∈ t, weight (edge 3) v → False := by
    decide
  exact key s hno hk

/-- The decision problem rejects the well-formed edge with bound `3`. -/
example : WellFormed (edge 3) ∧
    weightedIndependentSetK14DiamondFreeDec (bitEncode (edge 3)) = false :=
  ⟨edge_wellFormed 3,
    by simp [weightedIndependentSetK14DiamondFreeDec, bitDecode_bitEncode, edge_infeasible]⟩

/-- Malformed: one weight short. The set `{0}` weighs `5`, so the feasibility predicate accepts
the instance with bound `1`; the decision problem rejects it. -/
example : WeightedIndependentSetFeasible ((2, [(0, 1)], [5], 1) : WeightedIndependentSetInstance) ∧
    weightedIndependentSetK14DiamondFreeDec
      (bitEncode ((2, [(0, 1)], [5], 1) : WeightedIndependentSetInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], [5], 1) : WeightedIndependentSetInstance) :=
    fun h => absurd h.2.1 (by decide)
  exact ⟨⟨{0}, by simp, by decide⟩,
    by simp [weightedIndependentSetK14DiamondFreeDec, bitDecode_bitEncode, hw]⟩

/-- `K_{1,4}` embeds into the star with centre `0` as an induced subgraph. -/
private def k14Emb :
    completeBipartiteGraph (Fin 1) (Fin 4) ↪g SimpleGraph.starGraph (0 : Fin 5) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  inj' := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subsingleton.elim a b)
    · exact absurd h.symm (Fin.succ_ne_zero b)
    · exact absurd h (Fin.succ_ne_zero a)
    · exact congrArg Sum.inr (Fin.succ_injective _ h)
  map_rel_iff' := by
    intro a b
    show (SimpleGraph.starGraph (0 : Fin 5)).Adj (Sum.elim (fun _ => 0) Fin.succ a)
      (Sum.elim (fun _ => 0) Fin.succ b) ↔ _
    rcases a with a | a <;> rcases b with b | b <;>
      simp [SimpleGraph.starGraph_adj, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- Malformed: the star is an induced `K_{1,4}`. Its leaves are independent with weight `4`, so
the feasibility predicate accepts it; the decision problem rejects it. -/
example : WeightedIndependentSetFeasible star ∧
    weightedIndependentSetK14DiamondFreeDec (bitEncode star) = false := by
  have hstar : Graph star = SimpleGraph.starGraph 0 := by
    ext u v
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      SimpleGraph.starGraph_adj]
    fin_cases u <;> fin_cases v <;> decide
  have hw : ¬ WellFormed star := fun h => h.2.2.1 (by rw [hstar]; exact ⟨k14Emb⟩)
  refine ⟨⟨{1, 2, 3, 4}, ?_, by decide⟩,
    by simp [weightedIndependentSetK14DiamondFreeDec, bitDecode_bitEncode, hw]⟩
  intro u hu v hv huv h
  rw [hstar, SimpleGraph.starGraph_adj] at h
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases h with ⟨-, rfl | rfl⟩ <;> simp_all

/-- Malformed: the diamond is an induced diamond. Its non-adjacent pair `{0, 1}` weighs `2`, so
the feasibility predicate accepts it; the decision problem rejects it. -/
example : WeightedIndependentSetFeasible diamondI ∧
    weightedIndependentSetK14DiamondFreeDec (bitEncode diamondI) = false := by
  have hd : Graph diamondI = ColoringK4ClawDiamondFree.diamond := by
    ext u v
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      ColoringK4ClawDiamondFree.diamond, SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj,
      Set.mem_singleton_iff]
    fin_cases u <;> fin_cases v <;> decide
  have hw : ¬ WellFormed diamondI := fun h => h.2.2.2 (by rw [hd])
  refine ⟨⟨{0, 1}, ?_, by decide⟩,
    by simp [weightedIndependentSetK14DiamondFreeDec, bitDecode_bitEncode, hw]⟩
  intro u hu v hv huv h
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : weightedIndependentSetK14DiamondFreeDec [true] = false := by
  have h : bitDecode (α := WeightedIndependentSetInstance) [true] = none := rfl
  simp [weightedIndependentSetK14DiamondFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.WeightedIndependentSetK14DiamondFree
