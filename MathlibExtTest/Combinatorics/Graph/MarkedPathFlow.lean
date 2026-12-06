/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Graph.MarkedPathFlow
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Examples of marked path flow

Two parallel arcs enter a middle vertex and two leave it. Pairing the marked arcs together
or apart gives different marked weights without changing any of the four arc loads.
-/

open MathlibExt.Combinatorics.Graph.ArcNetwork

namespace MarkedPathFlowTest

private def tail (e : Fin 4) : Fin 3 := if e < 2 then 0 else 1
private def head (e : Fin 4) : Fin 3 := if e < 2 then 1 else 2
private def marks : Finset (Fin 4) := {0, 2}
private def routes (cross : Bool) (i : Fin 2) : List (Fin 4) :=
  if i = 0 then [0, if cross then 3 else 2] else [1, if cross then 2 else 3]

private theorem walks (cross : Bool) (i : Fin 2) : IsArcWalk tail head 0 2 (routes cross i) := by
  cases cross <;> fin_cases i <;> exact walk_cons_mk rfl (walk_singleton rfl rfl)

private theorem cover (cross : Bool) :
    edgeVolume (routes cross) (fun _ => 3 / 2) = fun _ => 3 / 2 := by
  funext e
  cases cross <;> fin_cases e <;> norm_num [edgeVolume, Fin.sum_univ_two, routes, List.count_cons]

private theorem weight (cross : Bool) :
    markedPathWeight marks (routes cross) (fun _ => 3 / 2) = if cross then 3 else 3 / 2 := by
  cases cross <;> norm_num [markedPathWeight, Fin.sum_univ_two, routes, marks]

private theorem attained (cross : Bool) : (if cross then 3 else 3 / 2 : ℝ) ∈
    attainableMarkedWeights tail head 0 2 (fun _ => 3 / 2) marks :=
  ⟨Fin 2, inferInstance, routes cross, fun _ => 3 / 2, walks cross, fun _ => by norm_num,
    cover cross, weight cross⟩

-- The path with labels [0,2] contributes only once; the crossed paths each contribute.
example : markedPathWeight marks (routes false) (fun _ => 3 / 2) ≠
    markedPathWeight marks (routes true) (fun _ => 3 / 2) := by
  rw [weight, weight]
  norm_num

private theorem rank_increases (e : Fin 4) : (tail e).val < (head e).val := by
  fin_cases e <;> decide

-- These are actual extrema over all decompositions, not just the scores of two chosen ones.
example : IsLeast (attainableMarkedWeights tail head 0 2 (fun _ => 3 / 2) marks) (3 / 2) ∧
    IsGreatest (attainableMarkedWeights tail head 0 2 (fun _ => 3 / 2) marks) 3 := by
  refine ⟨⟨attained false, ?_⟩, ⟨attained true, ?_⟩⟩
  · intro z hz
    exact load_le_of_mem_attainableMarkedWeights hz Fin.val rank_increases (e := 0) (by decide)
  · intro z hz
    calc
      z ≤ _ := le_outflow_of_mem_attainableMarkedWeights hz (by decide)
      _ = 3 := by
        norm_num [Matrix.mulVec_apply_eq_sum, incidenceMatrix, Fin.sum_univ_four, tail, head]

example : (5 / 2 : ℝ) ∈ attainableMarkedWeights tail head 0 2 (fun _ => 3 / 2) marks := by
  have h : (1 / 3 : ℝ) • (3 / 2 : ℝ) + (2 / 3 : ℝ) • (3 : ℝ) ∈
      attainableMarkedWeights tail head 0 2 (fun _ => 3 / 2) marks :=
    convex_attainableMarkedWeights _ _ _ _ _ _ (attained false) (attained true)
      (by norm_num) (by norm_num) (by norm_num)
  convert h using 1
  norm_num [smul_eq_mul]

-- Unequal coefficients distinguish the weight of a marked path from the number of such paths.
example : markedPathWeight marks (routes false) (fun i => if i = 0 then 2 / 5 else 7) = 2 / 5 := by
  norm_num [markedPathWeight, Fin.sum_univ_two, routes, marks]

example : markedPathWeight ∅ (routes false) (fun _ => 3 / 2) = 0 ∧
    markedPathWeight Finset.univ (routes false) (fun _ => 3 / 2) = 3 := by
  norm_num [markedPathWeight, Fin.sum_univ_two, routes]

-- Both marked labels can carry zero while an unmarked path still carries positive flow.
example :
    let w : Fin 2 → ℝ := fun i => if i = 0 then 0 else 3 / 2
    markedPathWeight marks (routes false) w = 0 ∧ edgeVolume (routes false) w 1 = 3 / 2 := by
  norm_num [markedPathWeight, edgeVolume, Fin.sum_univ_two, routes, marks, List.count_cons]

-- No paths are needed for zero loads, even on a graph with no arcs at all.
example {V E : Type*} [DecidableEq E] (a b : E → V) (s t : V) (M : Finset E) :
    0 ∈ attainableMarkedWeights a b s t (fun _ => 0) M := by
  refine ⟨Fin 0, inferInstance, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, ?_, ?_⟩
  · funext e
    simp [edgeVolume]
  · simp [markedPathWeight]

-- The original head survives on an unmarked label; only the marked label goes to the new sink.
example : redirectedHead marks head 0 = none ∧ redirectedHead marks head 1 = some 1 := by
  decide

private theorem parallel_max {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (s t : V) (hst : s ≠ t) (cap : E → ℝ) (hc : ∀ e, 0 ≤ cap e) :
    maximumArcFlowValue (fun _ => s) (fun _ => t) cap s t = ∑ e, cap e := by
  have val (g : E → ℝ) :
      -((incidenceMatrix (fun _ : E => s) (fun _ => t)).mulVec g s) = ∑ e, g e := by
    simp [incidence_mulVec, hst.symm]
  have hf : IsArcFeasible (fun _ => s) (fun _ => t) cap s t cap := by
    refine ⟨hc, fun _ => le_rfl, fun v hvs hvt => ?_⟩
    simp [incidence_mulVec, hvs.symm, hvt.symm]
  have h := isGreatest_maximumArcFlowValue (fun _ => s) (fun _ => t) cap hc s t hst
  obtain ⟨g, hg, he⟩ := h.1
  apply le_antisymm
  · calc
      _ = ∑ e, g e := he.symm.trans (val g)
      _ ≤ ∑ e, cap e := Finset.sum_le_sum fun e _ => hg.2.1 e
  · rw [← val cap]
    exact h.2 ⟨cap, hf, rfl⟩

private noncomputable def cap (e : Fin 2) : ℝ := if e = 0 then 1 / 2 else 3 / 2
private theorem cap_nonneg (e : Fin 2) : 0 ≤ cap e := by fin_cases e <;> norm_num [cap]

-- Both labels redirect to the very same ordered pair. Their two capacities must add.
example : maximumFirstHitFlow (fun _ => false) (fun _ => true) cap false Finset.univ = 2 := by
  have heads : redirectedHead Finset.univ (fun _ : Fin 2 => true) = fun _ => none := by
    funext e
    simp [redirectedHead]
  unfold maximumFirstHitFlow
  rw [heads, parallel_max (some false) none (by decide) cap cap_nonneg]
  norm_num [Fin.sum_univ_two, cap]

-- Deleting label 0 keeps the other parallel label and just its capacity.
example : maximumAvoidingFlow (fun _ => false) (fun _ => true) cap false true {0} = 3 / 2 := by
  let j : {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))} := ⟨1, by decide⟩
  unfold maximumAvoidingFlow
  rw [parallel_max false true (by decide)
    (fun e : {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))} => cap e.1) (fun e => cap_nonneg e.1)]
  have unique (i : {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))}) : i = j := by
    have only_one : ∀ k : Fin 2, k ∉ ({0} : Finset (Fin 2)) → k = 1 := by decide
    exact Subtype.ext (only_one i.val i.property)
  calc
    (∑ i : {i : Fin 2 // i ∉ ({0} : Finset (Fin 2))}, cap i.1) = cap j.1 :=
      Finset.sum_eq_single j (fun i _ hij => (hij (unique i)).elim) (by simp)
    _ = 3 / 2 := by norm_num [j, cap]

end MarkedPathFlowTest
