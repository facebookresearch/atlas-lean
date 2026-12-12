/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LocalConnectionEquilibria
import Mathlib.Tactic

open scoped NNReal
open MathlibExt.GameTheory.LocalConnection SimpleGraph Finset

-- Leaves pay for their own spokes. In particular, this tests stability against exchanging
-- the purchased spoke for links to other leaves, not just against buying extra links.
private def leavesBuy (u : Fin 4) : Strategy (Fin 4) u :=
  if h : u = 0 then ∅ else {⟨0,Ne.symm h⟩}

private theorem leaf_buys (i j : Fin 4) : buys leavesBuy i j ↔ i ≠ 0 ∧ j = 0 := by
  by_cases h : i = 0
  · subst i; simp [buys,leavesBuy]
  · simp [buys,leavesBuy,h]; aesop

private theorem leaf_net : network leavesBuy = starGraph 0 := by
  apply SimpleGraph.ext; funext i j; apply propext
  rw [network_adj_iff,leaf_buys,leaf_buys,starGraph_adj]; grind

example : IsPurchaseEquilibrium 7 leavesBuy ∧ ¬ IsPurchaseEquilibrium (1/2) leavesBuy := by
  refine ⟨equilibrium_of_star _ (by norm_num) _ 0 leaf_net ?_,?_⟩
  · intro i j; rw [leaf_buys,leaf_buys]; tauto
  · intro h
    have ht := h.distance_bounds.2.1 (by norm_num)
    have ad : (network leavesBuy).Adj 1 2 := by rw [ht]; decide
    rw [leaf_net,starGraph_adj] at ad; norm_num at ad

-- On two vertices, losing the only link costs infinity. The complete graph is also a
-- star, so even a price strictly above one need not make a complete two-player profile unstable.
private def pairBuy (u : Bool) : Strategy Bool u := if h : u then {⟨false,by simp_all⟩} else ∅

example (a : ℝ≥0) : IsPurchaseEquilibrium a pairBuy := by
  have b (i j : Bool) : buys pairBuy i j ↔ i = true ∧ j = false := by
    cases i <;> cases j <;> simp [buys,pairBuy]
  have hs : network pairBuy = starGraph false := by
    apply SimpleGraph.ext; funext i j; apply propext
    cases i <;> cases j <;> simp [network_adj_iff, b, starGraph_adj]
  have ht : network pairBuy = ⊤ := by
    apply SimpleGraph.ext; funext i j; apply propext
    cases i <;> cases j <;> simp [network_adj_iff, b, top_adj]
  have hu : ∀ i j, buys pairBuy i j → ¬buys pairBuy j i := by
    intro i j; rw [b,b]; aesop
  rcases le_total a 1 with h|h
  · exact equilibrium_of_complete a h pairBuy ht hu
  · exact equilibrium_of_star a h pairBuy false hs hu

private def orderedBuy (u : Fin 3) : Strategy (Fin 3) u := univ.filter (fun v => u < v.val)

private theorem ordered_link (i j : Fin 3) : buys orderedBuy i j ↔ i < j := by
  simp only [buys,orderedBuy,mem_filter,mem_univ,true_and]; constructor
  · rintro ⟨_,h⟩; exact h
  · intro h; exact ⟨Ne.symm (ne_of_lt h),h⟩

private theorem ordered_eq (a : ℝ≥0) : IsPurchaseEquilibrium a orderedBuy ↔ a ≤ 1 := by
  apply equilibrium_complete_iff a orderedBuy (by decide)
  · apply SimpleGraph.ext; funext i j; apply propext
    rw [network_adj_iff,ordered_link,ordered_link,top_adj]; omega
  · intro i j; rw [ordered_link,ordered_link]; omega

-- With three vertices the payer of one triangle side can drop it, unlike the two-vertex case.
example : ¬ IsPurchaseEquilibrium 2 orderedBuy := fun h => (by norm_num : ¬(2 : ℝ≥0) ≤ 1)
  ((ordered_eq 2).mp h)

-- The benchmark quantifies over arbitrary profiles, allowing two buyers for an edge.
example (r : Profile (Fin 3)) : socialCost (1/2) orderedBuy ≤ socialCost (1/2) r :=
  ((ordered_eq (1/2)).mpr (by norm_num)).min_social_cost (by norm_num) r
