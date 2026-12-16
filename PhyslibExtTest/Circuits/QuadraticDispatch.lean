/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Circuits.QuadraticDispatch
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

@[expose] public section

open PhyslibExt.Circuits.QuadraticDispatch

namespace PhyslibExtTest.Circuits.QuadraticDispatch

-- A common price of 8 puts one unit at its upper limit, one inside and one at zero.
private lemma limits : (fun _ : Fin 3 => (0 : ℝ)) ≤ fun _ => 3 := fun _ => by norm_num

private lemma schedule :
    dispatch (fun _ => 1) ![0, 4, 10] limits 8 = ![3, 2, 0] := by
  norm_num [funext_iff, Fin.forall_fin_succ, dispatch, Set.coe_projIcc, max_def, min_def]

private lemma clears :
    ∑ i, dispatch (fun _ => 1) ![0, 4, 10] limits 8 i = 5 := by
  rw [schedule]
  norm_num [Fin.sum_univ_succ]

-- Certify this particular schedule against every feasible competitor.
example : IsMinOn (cost (fun _ => 1) ![0, 4, 10] (fun _ => 0))
    (feasible (fun _ => 0) (fun _ => 3) 5) ![3, 2, 0] := by
  apply (isMinOn_iff_eq_dispatch (fun _ => zero_lt_one) limits _ clears ?_).mpr
  · exact schedule.symm
  · norm_num [feasible, Fin.forall_fin_succ, Fin.sum_univ_succ]

-- The quadratic gap gives a lower bound for moving one unit from generator 0 to 2.
example : (21 : ℝ) + 2 ≤ cost (fun _ => 1) ![0, 4, 10] (fun _ => 0) ![2, 2, 1] := by
  have hg := cost_gap (fun _ => zero_lt_one) limits (fun _ => 0) clears (q := ![2, 2, 1])
    (by norm_num [feasible, Fin.forall_fin_succ, Fin.sum_univ_succ])
  rw [schedule] at hg
  convert hg using 1
  norm_num [cost, Fin.sum_univ_succ]

-- A fixed unit clears the same demand at two distinct prices.
private lemma fixedLimits : (fun _ : Fin 1 => (2 : ℝ)) ≤ fun _ => 2 := le_rfl

example :
    (∑ i, dispatch (fun _ => 1) (fun _ => 0) fixedLimits 0 i) = 2 ∧
    (∑ i, dispatch (fun _ => 1) (fun _ => 0) fixedLimits 9 i) = 2 := by
  norm_num [dispatch, Set.coe_projIcc, max_def, min_def, Fin.sum_univ_succ]

-- Both endpoints of the three-unit fleet's capacity interval clear.
example :
    (∃ t, ∑ i, dispatch (fun _ => 1) ![0, 4, 10] limits t i = 0) ∧
    (∃ t, ∑ i, dispatch (fun _ => 1) ![0, 4, 10] limits t i = 9) := by
  simp_rw [exists_clearing_price_iff (fun _ => zero_lt_one)]
  norm_num [Fin.sum_univ_succ]

-- Demand above the aggregate upper limit cannot clear.
example : ¬ ∃ t, ∑ i, dispatch (fun _ => 1) ![0, 4, 10] limits t i = 10 := by
  rw [exists_clearing_price_iff (fun _ => zero_lt_one)]
  norm_num [Fin.sum_univ_succ]

-- A fleet with no generators admits exactly one optimal schedule at zero demand.
example (a b c lo hi : Fin 0 → ℝ) :
    ∃! p, p ∈ feasible lo hi 0 ∧ IsMinOn (cost a b c) (feasible lo hi 0) p := by
  rw [existsUnique_optimal_iff (fun i => Fin.elim0 i) b c (fun i => Fin.elim0 i)]
  simp

end PhyslibExtTest.Circuits.QuadraticDispatch
