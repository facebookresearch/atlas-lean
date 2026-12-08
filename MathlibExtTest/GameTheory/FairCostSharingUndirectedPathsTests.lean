/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairCostSharingUndirectedPaths

/-! # Tests for undirected fair cost-sharing path games -/

open MathlibExt.GameTheory.PotentialGame
open scoped NNReal

namespace FairCostSharingUndirectedPathsTests

private abbrev triangle : SimpleGraph (Fin 3) := ⊤

private def direct : triangle.Path 0 1 := SimpleGraph.Path.singleton (by decide)

private def detour : triangle.Path 0 1 :=
  ⟨.cons (v := 2) (by decide) (.cons (by decide) .nil), by
    rw [SimpleGraph.Walk.isPath_def]
    decide⟩

private abbrev unitGame (n : ℕ) :=
  triangle.fairCostSharing (fun _ : Fin n => 0) (fun _ => 1) (fun _ => (1 : ℝ≥0))

-- Going around the triangle uses two prescribed undirected resources.
private theorem detour_uses : (unitGame 1).uses 0 detour = {s(0, 2), s(2, 1)} := by
  rw [SimpleGraph.fairCostSharing_uses]
  rfl

-- The same resource is used in both directions, and it is charged the prescribed unit cost.
private theorem reversed_path_uses_same_edge : (unitGame 1).uses 0 direct =
    (triangle.fairCostSharing (fun _ : Fin 1 => 1) (fun _ => 0) (fun _ => (1 : ℝ≥0))).uses
      0 (SimpleGraph.Path.singleton (by decide)) ∧
    (unitGame 1).edgeCost s(0, 1) = 1 := by
  constructor
  · rw [SimpleGraph.fairCostSharing_uses, SimpleGraph.fairCostSharing_uses]
    change ({s((0 : Fin 3), 1)} : Finset _) = {s(1, 0)}
    rw [Sym2.eq_swap]
  · exact (triangle.fairCostSharing_edgeCost (fun _ : Fin 1 => 0) (fun _ => 1)
      (fun _ => (1 : ℝ≥0)) s(0, 1)).trans NNReal.coe_one

-- A player whose endpoints coincide can choose the empty path.
private theorem nil_uses :
    (triangle.fairCostSharing (fun _ : Fin 1 => 2) (fun _ => 2) (fun _ => (1 : ℝ≥0))).uses
      0 SimpleGraph.Path.nil = ∅ := by
  rw [SimpleGraph.fairCostSharing_uses]
  rfl

private theorem networkCost_const {n : ℕ} (hn : 0 < n) (p : triangle.Path 0 1) :
    (unitGame n).networkCost (fun _ => p) = (p.val.edges.toFinset.card : ℝ) := by
  classical
  have hfilter :
      (Finset.univ.filter fun e => 0 < (unitGame n).toCongestionGame.load (fun _ => p) e) =
        p.val.edges.toFinset := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change 0 < (Finset.univ.filter fun _ : Fin n => e ∈ p.val.edges.toFinset).card ↔ _
    by_cases he : e ∈ p.val.edges.toFinset <;> simp [he, hn]
  unfold FairCostSharing.networkCost
  rw [hfilter]
  simp [unitGame]

-- The boundary player count is the theorem's threshold. The graph has three vertices,
-- two feasible routes, and the reference profiles cost one and two respectively.
private theorem triangle_price_of_stability : ∃ n : ℕ, 2 ≤ n ∧
    ∃ s, IsPureNash (unitGame n).toCongestionGame.cost s ∧
      (unitGame n).networkCost s ≤ Real.harmonicNumber ((n : ℝ) / 2) + 1 ∧
      (unitGame n).networkCost s ≤ (Real.harmonicNumber ((n : ℝ) / 2) + 1) * 2 := by
  obtain ⟨n, hn, bound⟩ := FairCostSharing.exists_isPureNash_networkCost_le_harmonicNumber_half_add
    (ε := 1) zero_lt_one
  have hnCard : n ≤ Fintype.card (Fin n) := by simp
  have hpath (i : Fin n) : triangle.Reachable ((fun _ : Fin n => 0) i) ((fun _ : Fin n => 1) i) :=
    direct.val.reachable
  -- This ascription only pins the theorem's `SimpleGraph` argument.
  have boundOnGraphs : ∀ G : SimpleGraph (Fin 3), _ := bound hnCard
  obtain ⟨s, hs, hcost⟩ := boundOnGraphs triangle (fun _ => 0) (fun _ => 1) (fun _ => 1) hpath
  have hnPos : 0 < n := by omega
  have hDirect : (unitGame n).networkCost (fun _ => direct) = 1 :=
    (networkCost_const hnPos direct).trans (by
      exact_mod_cast (show direct.val.edges.toFinset.card = 1 by decide))
  have hDetour : (unitGame n).networkCost (fun _ => detour) = 2 :=
    (networkCost_const hnPos detour).trans (by
      exact_mod_cast (show detour.val.edges.toFinset.card = 2 by decide))
  refine ⟨n, hn, s, hs, ?_, ?_⟩
  · simpa only [unitGame, Fintype.card_fin, hDirect, mul_one] using hcost (fun _ => direct)
  · simpa only [unitGame, Fintype.card_fin, hDetour] using hcost (fun _ => detour)

end FairCostSharingUndirectedPathsTests
