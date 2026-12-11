/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Neuroscience.OllivierRicciConnectome
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Curvature on a weighted four-region path

The path has weights `3,1,3`. On its middle edge the coordinate gives a transport
lower bound of two, and an explicit coupling achieves it. Thus curvature can be negative.
-/

namespace DomainsTest.Biology.Neuroscience.OllivierRicciConnectome

open Connectome WeightedGraphSignal MathlibExt.Probability.FiniteTransport
open scoped Matrix BigOperators

-- No graph or walk kernel: these two sites are at distance two, not one hop.
private def atom (i : Fin 2) : {p : Fin 2 → ℝ // IsDist p} :=
  ⟨fun j => if j = i then 1 else 0, fun j => by by_cases h : j = i <;> simp [h], by simp⟩

private def twoPointCost (i j : Fin 2) : ℝ := if i = j then 0 else 2

example : ∃ π, IsCoupling (atom 0).val (atom 1).val π ∧
    transportCost twoPointCost π = 2 ∧ earthmover twoPointCost (atom 0) (atom 1) = 2 := by
  obtain ⟨π, hπ, hmin⟩ := Weights.exists_optimalPlan_general twoPointCost (atom 0) (atom 1)
  have hr := hπ.2.1 0
  have hc := hπ.2.2 0
  norm_num [atom, Fin.sum_univ_two] at hr hc
  have hcost : transportCost twoPointCost π = 2 := by
    norm_num [transportCost, twoPointCost, Fin.sum_univ_two]
    linarith [hπ.1 0 0, hπ.1 1 0]
  exact ⟨π, hπ, hcost, hmin.symm.trans hcost⟩

private def weights : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 3, 0, 0; 3, 0, 1, 0; 0, 1, 0, 3; 0, 0, 3, 0]

private def network : Weights (Fin 4) where
  weight := weights
  symmetric := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  nonneg := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [weights]
  loopless := by intro i; fin_cases i <;> rfl

local notation "G" => posWeightGraph network.weight

private theorem graph_eq : (G) = SimpleGraph.pathGraph 4 := by
  ext u v
  rw [network.adj_iff_pos, SimpleGraph.pathGraph_adj]
  fin_cases u <;> fin_cases v <;> norm_num [network, weights]

private theorem middle : (G).Adj 1 2 := network.adj_iff_pos.mpr (by norm_num [network, weights])

private theorem left : (G).Adj 0 1 := network.adj_iff_pos.mpr (by norm_num [network, weights])

private theorem right : (G).Adj 2 3 := network.adj_iff_pos.mpr (by norm_num [network, weights])

-- Unequal strengths give unequal probabilities; full idleness is a point mass.
example : (network.neighborLaw 1 (network.strength_pos middle)).val 0 = 3 / 4 ∧
    (network.neighborLaw 1 (network.strength_pos middle)).val 2 = 1 / 4 ∧
    (network.stepLaw 1 1 (network.strength_pos middle)).val 1 = 1 := by
  norm_num [Weights.neighborLaw, Weights.stepLaw, degree, network, weights, Fin.sum_univ_succ]

private theorem coordinate_le_hops (u v : Fin 4) : |(u.val : ℝ) - v.val| ≤ (G).dist u v := by
  have hc : (G).Connected := by
    rw [graph_eq]
    exact SimpleGraph.connected_pathGraph_add_one 3
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist u v
  rw [← hp]
  clear hp
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hstep : |(a.val : ℝ) - b.val| ≤ 1 := by
      rw [graph_eq, SimpleGraph.pathGraph_adj] at hab
      rcases hab with h | h
      · have hh : (a.val : ℝ) + 1 = b.val := by exact_mod_cast h
        rw [abs_le]; constructor <;> linarith
      · have hh : (b.val : ℝ) + 1 = a.val := by exact_mod_cast h
        rw [abs_le]; constructor <;> linarith
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [abs_sub_le (a.val : ℝ) b.val c.val, hstep, ih]

private theorem middle_distance :
    network.stepDistance 0 1 2 (network.strength_pos middle)
      (network.strength_pos middle.symm) = 2 := by
  let p := network.stepLaw 0 1 (network.strength_pos middle)
  let q := network.stepLaw 0 2 (network.strength_pos middle.symm)
  change earthmover (fun u v => ((G).dist u v : ℝ)) p q = 2
  apply le_antisymm
  · let π : Matrix (Fin 4) (Fin 4) ℝ :=
      !![0, 1/4, 0, 1/2; 0, 0, 0, 0; 0, 0, 0, 1/4; 0, 0, 0, 0]
    have hπ : IsCoupling p.val q.val π := by
      refine ⟨?_, ?_, ?_⟩
      · intro i j
        fin_cases i <;> fin_cases j <;> norm_num [π]
      · intro i
        fin_cases i <;>
          norm_num [p, π, Weights.neighborLaw, degree, network, weights, Fin.sum_univ_succ]
      · intro j
        fin_cases j <;>
          norm_num [q, π, Weights.neighborLaw, degree, network, weights, Fin.sum_univ_succ]
    refine (earthmover_le_transportCost hπ).trans ?_
    have hd : (G).dist 0 3 ≤ 3 :=
      SimpleGraph.dist_le (.cons left (.cons middle (.cons right .nil)))
    have hb : ((G).dist 0 3 : ℝ) ≤ 3 := by exact_mod_cast hd
    norm_num [transportCost, π, Fin.sum_univ_succ, SimpleGraph.dist_eq_one_iff_adj.mpr left,
      SimpleGraph.dist_eq_one_iff_adj.mpr right]
    linarith
  · have h := bias_le_earthmover (S := p) (T := q) coordinate_le_hops
    convert h using 1
    norm_num [bias, p, q, Weights.neighborLaw, degree, network, weights, Fin.sum_univ_succ]

example : network.edgeCurvature 0 middle = -1 := by
  norm_num [Weights.edgeCurvature, Weights.pairCurvature, middle_distance,
    SimpleGraph.dist_eq_one_iff_adj.mpr middle]

-- At the nonadjacent endpoints the walk laws are point masses at the two middle regions.
private theorem end_hops : (G).dist 0 3 = 3 := by
  apply le_antisymm (SimpleGraph.dist_le (.cons left (.cons middle (.cons right .nil))))
  have h := coordinate_le_hops 0 3
  norm_num at h
  exact_mod_cast h

example : network.pairCurvature 0 (x := 0) (y := 3) (by rw [end_hops]; decide) = 2/3 := by
  let p := network.stepLaw 0 0 (network.strength_pos left)
  let q := network.stepLaw 0 3 (network.strength_pos right.symm)
  have hW : earthmover (fun u v => ((G).dist u v : ℝ)) p q = 1 := by
    apply le_antisymm
    · refine (earthmover_le_transportCost (isCoupling_mul p.property q.property)).trans ?_
      norm_num [transportCost, p, q, Weights.neighborLaw, degree, Fin.sum_univ_four,
        network, weights]
      exact (SimpleGraph.dist_eq_one_iff_adj.mpr middle).le
    · have h := bias_le_earthmover (S := p) (T := q) coordinate_le_hops
      convert h using 1
      norm_num [bias, p, q, Weights.neighborLaw, degree, network, weights, Fin.sum_univ_succ]
  change 1 - earthmover _ p q / (G).dist 0 3 = _
  norm_num [hW, end_hops]

-- The node sum counts both incident edges once; the weighted sum uses 3/4 and 1/4.
example : network.nodeCurvature 1 =
      network.edgeCurvature 0 left.symm + network.edgeCurvature 0 middle ∧
    network.weightedNodeCurvature 1 = 3/4 * network.edgeCurvature 0 left.symm +
      1/4 * network.edgeCurvature 0 middle := by
  classical
  have h11 : ¬ (G).Adj 1 1 := (G).loopless.irrefl _
  have h13 : ¬ (G).Adj 1 3 := by rw [network.adj_iff_pos]; norm_num [network, weights]
  simp only [Weights.nodeCurvature, Weights.weightedNodeCurvature, Fin.sum_univ_four,
    dite_eq_left left.symm, dite_eq_left middle, dite_eq_right h11, dite_eq_right h13, add_zero]
  norm_num [Weights.neighborLaw, degree, network, weights, Fin.sum_univ_succ]

-- No transition law is asserted at an isolate, but both incident-edge sums still exist.
private def isolate : Weights Unit where
  weight := 0
  symmetric := by rfl
  nonneg := fun _ _ => le_rfl
  loopless := fun _ => rfl

example : isolate.nodeCurvature () = 0 ∧ isolate.weightedNodeCurvature () = 0 := by
  simp [Weights.nodeCurvature, Weights.weightedNodeCurvature]

end DomainsTest.Biology.Neuroscience.OllivierRicciConnectome
