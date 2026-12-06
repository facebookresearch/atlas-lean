/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CaterpillarArboricityTwoDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : CaterpillarArboricityTwoInstance) :
    caterpillarArboricityTwoDec (bitEncode i) = true ↔
      WellFormed i ∧ CaterpillarArboricityTwoFeasible i := by
  simp [caterpillarArboricityTwoDec, bitDecode_bitEncode]

/-- The edgeless graph is a caterpillar forest: each component is one vertex, a path of
length `0`. -/
private theorem bot_caterpillar (n : ℕ) : IsCaterpillarForest (⊥ : SimpleGraph (Fin n)) := by
  refine ⟨SimpleGraph.isAcyclic_bot, fun c => ?_⟩
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    refine ⟨v, v, SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, fun w hw => Or.inl ?_⟩
    have hr := SimpleGraph.ConnectedComponent.exact hw
    rw [SimpleGraph.reachable_bot] at hr
    simp [hr]

/-- An acyclic graph on `Fin n` has at most `n - 1` edges. -/
private theorem ncard_le_of_acyclic {n : ℕ} [NeZero n] {H : SimpleGraph (Fin n)}
    (h : H.IsAcyclic) : H.edgeSet.ncard + 1 ≤ n := by
  simpa using h.ncard_edgeSet_add_one_le_card

/-- The complete graph on `Fin n` has `n (n - 1) / 2` edges. -/
private theorem ncard_top (n : ℕ) : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = n.choose 2 := by
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

/-- The single edge `0 - 1`. -/
private abbrev edge : CaterpillarArboricityTwoInstance := (2, [(0, 1)])

/-- The graph of `edge` is the complete graph on two vertices. -/
private theorem edge_graph : Graph edge = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  revert u v
  decide

/-- The edge is a caterpillar: the path `0 - 1` covers both vertices. -/
private theorem edge_caterpillar : IsCaterpillarForest (Graph edge) := by
  rw [edge_graph]
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  refine ⟨SimpleGraph.IsAcyclic.of_card_le_two (by simp), fun _ =>
    ⟨0, 1, hadj.toWalk, SimpleGraph.Walk.IsPath.mk' (by simp), fun v _ => Or.inl ?_⟩⟩
  fin_cases v <;> simp

/-- The edge splits as itself and the empty graph. -/
private theorem edge_feasible : CaterpillarArboricityTwoFeasible edge :=
  ⟨Graph edge, ⊥, sup_bot_eq _, disjoint_bot_right, edge_caterpillar, bot_caterpillar 2⟩

/-- `K₅` as an edge list. -/
private abbrev k5 : CaterpillarArboricityTwoInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)])

/-- The graph of `k5` is the complete graph on five vertices. -/
private theorem k5_graph : Graph k5 = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  revert u v
  decide

/-- `K₅` has `10` edges, but two forests on five vertices have at most `4 + 4 = 8`. -/
private theorem k5_infeasible : ¬ CaterpillarArboricityTwoFeasible k5 := by
  rintro ⟨H₁, H₂, hsup, -, h₁, h₂⟩
  have hc : (Graph k5).edgeSet.ncard = 10 := by
    rw [k5_graph]
    exact ncard_top 5
  have hle : (Graph k5).edgeSet.ncard ≤ H₁.edgeSet.ncard + H₂.edgeSet.ncard := by
    rw [← hsup, SimpleGraph.edgeSet_sup]
    exact Set.ncard_union_le _ _
  have e₁ := ncard_le_of_acyclic (n := 5) h₁.1
  have e₂ := ncard_le_of_acyclic (n := 5) h₂.1
  omega

/-- The decision problem accepts the encoding of `edge`. -/
example : caterpillarArboricityTwoDec (bitEncode edge) = true := by
  have hw : WellFormed edge := by unfold WellFormed; decide
  simp [caterpillarArboricityTwoDec, bitDecode_bitEncode, hw, edge_feasible]

/-- It rejects the encoding of the well-formed instance `K₅`. -/
example : WellFormed k5 ∧ caterpillarArboricityTwoDec (bitEncode k5) = false :=
  ⟨by unfold WellFormed; decide, by
    simp [caterpillarArboricityTwoDec, bitDecode_bitEncode, k5_infeasible]⟩

/-- A caterpillar forest is acyclic: the triangle, with three edges on three vertices, is not
one. -/
example : ¬ IsCaterpillarForest (⊤ : SimpleGraph (Fin 3)) := fun h => by
  have := ncard_le_of_acyclic h.1
  rw [ncard_top] at this
  simp at this

/-- Malformed: the edge listed in both orientations. Its graph is still the edge, so the
feasibility predicate alone accepts the instance; `WellFormed` rejects it. -/
example : CaterpillarArboricityTwoFeasible
      ((2, [(0, 1), (1, 0)]) : CaterpillarArboricityTwoInstance) ∧
    caterpillarArboricityTwoDec
      (bitEncode ((2, [(0, 1), (1, 0)]) : CaterpillarArboricityTwoInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : CaterpillarArboricityTwoInstance) := by
    unfold WellFormed; decide
  have hg : Graph ((2, [(0, 1), (1, 0)]) : CaterpillarArboricityTwoInstance) = Graph edge := by
    ext u v
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    revert u v
    decide
  refine ⟨⟨Graph edge, ⊥, by rw [sup_bot_eq, hg], disjoint_bot_right, edge_caterpillar,
    bot_caterpillar 2⟩, by simp [caterpillarArboricityTwoDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a self-loop. -/
example : ¬ WellFormed ((1, [(0, 0)]) : CaterpillarArboricityTwoInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : caterpillarArboricityTwoDec [true] = false := by
  have h : bitDecode (α := CaterpillarArboricityTwoInstance) [true] = none := rfl
  simp [caterpillarArboricityTwoDec, h]

end MetaMathlibExt.Complexity.NPComplete.CaterpillarArboricityTwo
