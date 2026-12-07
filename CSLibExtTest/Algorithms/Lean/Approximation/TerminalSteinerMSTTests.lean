/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.TerminalSteinerMST
import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for terminal MST and Steiner tree costs

Three terminals are pairwise distance two, and a fourth vertex is distance one
from each terminal. The optimal terminal spanning tree costs four; the optimal
Steiner tree uses the fourth vertex and costs three.
-/

namespace Cslib.Algorithms.Lean.Approximation.TerminalSteinerMST

open scoped BigOperators NNReal
open SimpleGraph
open Cslib.Algorithms.Lean.MinimumSpanningTree (IsMinimumSpanningTree)

private noncomputable def exampleCosts : Costs (Fin 4) where
  weight x y := if x = y then 0 else if x = 3 ∨ y = 3 then 1 else 2
  symmetric x y := by simp [eq_comm, or_comm]
  weight_self x := by simp

private def terminals : Finset (Fin 4) := Finset.univ.erase 3
private def ambient : Finset (Fin 4) := Finset.univ
private def rootTerminal : terminals := ⟨0, by decide⟩
private def hub : ambient := ⟨3, Finset.mem_univ _⟩

example : exampleCosts.edgeCost s(0, 1) = 2 ∧ exampleCosts.edgeCost s(3, 1) = 1 := by
  norm_num [exampleCosts]

example (x : Fin 4) : exampleCosts.edgeCost s(x, x) = 0 := by
  rw [Costs.edgeCost_mk, exampleCosts.weight_self]

private theorem exampleTriangle (x y z : Fin 4) :
    exampleCosts.weight x z ≤ exampleCosts.weight x y + exampleCosts.weight y z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;> norm_num [exampleCosts]

private theorem treeCostOfConstantEdges {S : Finset (Fin 4)} {G : SimpleGraph S} (hG : G.IsTree)
    (w : ℝ≥0) (hw : ∀ x y : S, G.Adj x y → exampleCosts.weight x.val y.val = w) :
    exampleCosts.graphCost G = (Fintype.card S - 1) • w := by
  classical
  have hcard : G.edgeFinset.card = Fintype.card S - 1 := by
    have h := hG.card_edgeFinset
    omega
  unfold Costs.graphCost
  calc
    (∑ e ∈ G.edgeFinset, exampleCosts.edgeCost (e.map Subtype.val)) =
        ∑ _e ∈ G.edgeFinset, w := by
      refine Finset.sum_congr rfl ?_
      intro e
      induction e using Sym2.inductionOn with
      | _ x y =>
        intro he
        exact hw x y (mem_edgeFinset.mp he)
    _ = _ := by rw [Finset.sum_const, hcard]

private theorem terminalGraphCost {G : SimpleGraph terminals} (hG : G.IsTree) :
    exampleCosts.graphCost G = 4 := by
  have hvertices : Fintype.card terminals = 3 := by decide
  rw [treeCostOfConstantEdges hG 2 ?_, hvertices]
  · norm_num [two_nsmul]
  · intro x y hxy
    have hx : x.val ≠ 3 := (Finset.mem_erase.mp x.property).1
    have hy : y.val ≠ 3 := (Finset.mem_erase.mp y.property).1
    simp [exampleCosts, hx, hy, mt Subtype.ext (G.ne_of_adj hxy)]

example : IsMinimumSpanningTree (exampleCosts.completeEdgeWeight terminals)
    (starGraph rootTerminal) := by
  rw [exampleCosts.isMinimumSpanningTree_iff_graphCost]
  refine ⟨isTree_starGraph _, ?_⟩
  intro U hU
  rw [terminalGraphCost (isTree_starGraph _), terminalGraphCost hU]

private theorem hubGraphCost : exampleCosts.graphCost (starGraph hub) = 3 := by
  have hvertices : Fintype.card ambient = 4 := by decide
  rw [treeCostOfConstantEdges (isTree_starGraph hub) 1 ?_, hvertices]
  · norm_num
  · intro x y hadj
    obtain ⟨hxy, hx | hy⟩ := starGraph_adj.mp hadj
    · subst x
      have hneq : (3 : Fin 4) ≠ y.val := fun h => hxy (Subtype.ext h)
      simp [exampleCosts, hub, hneq]
    · subst y
      have hneq : x.val ≠ (3 : Fin 4) := fun h => hxy (Subtype.ext h)
      simp [exampleCosts, hub, hneq]

private theorem one_le_edgeCost {S : Finset (Fin 4)} {G : SimpleGraph S}
    {e : Sym2 S} (he : e ∈ G.edgeSet) : (1 : ℝ≥0) ≤ exampleCosts.edgeCost (e.map Subtype.val) := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have hne : x.val ≠ y.val := mt Subtype.ext (G.ne_of_adj he)
    by_cases h : x.val = 3 ∨ y.val = 3 <;> simp [exampleCosts, hne, h]

private theorem sum_unit_costs {G : SimpleGraph ambient} [Fintype G.edgeSet] (hG : G.IsTree) :
    (∑ _e ∈ G.edgeFinset, (1 : ℝ≥0)) = 3 := by
  have hvertices : Fintype.card ambient = 4 := by decide
  have hedgeCount : G.edgeFinset.card = 3 := by
    have h := hG.card_edgeFinset
    omega
  simp [hedgeCount]

private theorem ambientTreeCostLowerBound {G : SimpleGraph ambient} (hG : G.IsTree) :
    (3 : ℝ≥0) ≤ exampleCosts.graphCost G := by
  classical
  unfold Costs.graphCost
  rw [← sum_unit_costs hG]
  exact Finset.sum_le_sum (fun _ he => one_le_edgeCost (mem_edgeFinset.mp he))

private def ambientZero : ambient := ⟨0, Finset.mem_univ _⟩
private def ambientOne : ambient := ⟨1, Finset.mem_univ _⟩

private theorem cost_gt_three_of_edge {G : SimpleGraph ambient} (hG : G.IsTree)
    (he : G.Adj ambientZero ambientOne) : (3 : ℝ≥0) < exampleCosts.graphCost G := by
  classical
  unfold Costs.graphCost
  rw [← sum_unit_costs hG]
  refine Finset.sum_lt_sum (fun _ hx => one_le_edgeCost (mem_edgeFinset.mp hx)) ?_
  exact ⟨s(ambientZero, ambientOne), mem_edgeFinset.mpr he, by
    norm_num [exampleCosts, ambientZero, ambientOne]⟩

-- Both stars span the same vertex set; only the cheaper one can be minimum.
example : ¬ IsMinimumSpanningTree (exampleCosts.completeEdgeWeight ambient)
    (starGraph ambientZero) := by
  intro h
  have hle := (exampleCosts.isMinimumSpanningTree_iff_graphCost.mp h).2
    (starGraph hub) (isTree_starGraph _)
  rw [hubGraphCost] at hle
  exact (not_lt_of_ge hle) (cost_gt_three_of_edge (isTree_starGraph _)
    (starGraph_center_adj (by decide)))

example : exampleCosts.IsMinimumSteinerTree terminals (starGraph hub) := by
  refine ⟨Finset.subset_univ _, isTree_starGraph _, ?_⟩
  intro S U hS hU
  rw [hubGraphCost]
  by_cases h : (3 : Fin 4) ∈ S
  · have hfull : S = ambient := by
      apply Finset.eq_univ_of_forall
      intro x
      by_cases hx : x = 3
      · simpa [hx] using h
      · exact hS (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩)
    subst S
    exact ambientTreeCostLowerBound hU
  · have hterm : S = terminals := by
      refine Finset.Subset.antisymm ?_ hS
      intro x hx
      exact Finset.mem_erase.mpr ⟨fun he => h (he ▸ hx), Finset.mem_univ _⟩
    subst S
    rw [terminalGraphCost hU]
    norm_num

example : ¬exampleCosts.IsMinimumSteinerTree terminals (starGraph rootTerminal) := by
  intro h
  have hcost := h.2.2 ambient (starGraph hub) (Finset.subset_univ _) (isTree_starGraph _)
  rw [terminalGraphCost (isTree_starGraph _), hubGraphCost] at hcost
  norm_num at hcost

-- The public guarantee applies to the nonterminal hub tree, without a minimality premise.
example (T : SimpleGraph terminals)
    (hT : IsMinimumSpanningTree (exampleCosts.completeEdgeWeight terminals) T) :
    exampleCosts.graphCost T ≤ 6 := by
  have h := (exampleCosts.terminalMST_two_approx terminals ⟨0, by decide⟩ exampleTriangle).2.2
    T hT ambient (starGraph hub) (Finset.subset_univ _) (isTree_starGraph _)
  rw [hubGraphCost] at h
  norm_num at h ⊢
  exact h

private def zeroCosts : Costs (Fin 2) where
  weight _ _ := 0
  symmetric _ _ := rfl
  weight_self _ := rfl

-- A singleton terminal set is allowed, and distinct vertices may have zero distance.
example : ∃ (T : SimpleGraph ({0} : Finset (Fin 2))) (S : Finset (Fin 2)) (U : SimpleGraph S),
    IsMinimumSpanningTree (zeroCosts.completeEdgeWeight {0}) T ∧
      zeroCosts.IsMinimumSteinerTree {0} U ∧ zeroCosts.graphCost T = 0 := by
  classical
  obtain ⟨⟨T, hT⟩, ⟨S, U, hU⟩, hbound⟩ :=
    zeroCosts.terminalMST_two_approx {0} (Finset.singleton_nonempty _) (by simp [zeroCosts])
  have hzero : zeroCosts.graphCost U = 0 := by
    unfold Costs.graphCost
    apply Finset.sum_eq_zero
    intro e _
    induction e using Sym2.inductionOn with
    | _ x y => rfl
  refine ⟨T, S, U, hT, hU, le_antisymm ?_ zero_le⟩
  simpa [hzero] using hbound T hT S U hU.1 hU.2.1

end Cslib.Algorithms.Lean.Approximation.TerminalSteinerMST
