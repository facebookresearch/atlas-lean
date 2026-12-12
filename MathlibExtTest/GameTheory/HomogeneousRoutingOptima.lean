/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.HomogeneousRoutingOptima
import Mathlib.Tactic

open MathlibExt.GameTheory.SelfishRouting MathlibExt.GameTheory.SelfishRouting.RoutingInstance
open Finset

-- Two parallel routes with respective slopes one and two.
private def two : RoutingInstance (Fin 2) Unit (Fin 2) where
  commodity _ := ()
  edges e := {e}
  latency e x := if e = 0 then x else 2 * x

private noncomputable def eqFlow : Fin 2 → ℝ := ![2 / 3, 1 / 3]
private def allOnOne : Fin 2 → ℝ := ![1, 0]

private theorem loads (f : Fin 2 → ℝ) (e : Fin 2) : two.edgeFlow f e = f e := by
  exact pigou_edgeFlow f e

private theorem feasible : two.IsFeasible (fun _ => 1) eqFlow := by
  constructor
  · intro e; fin_cases e <;> norm_num [eqFlow]
  · intro _; norm_num [two, eqFlow, Fin.sum_univ_two]

private theorem equilibrium : two.IsWardrop eqFlow := by
  intro i j _ _; simp only [pathLatency, loads]
  fin_cases i <;> fin_cases j <;> norm_num [two, eqFlow]

-- Equilibrium solves a true constrained minimum, even against all asymmetric splits.
example (g : Fin 2 → ℝ) (hg : two.IsFeasible (fun _ => 1) g) : two.cost eqFlow ≤ two.cost g := by
  apply ((isWardrop_iff_minimizes_cost_of_power (N := two) (p := 1)
    (a := fun e => if e = 0 then 1 else 2) (by norm_num) (fun e => by split <;> norm_num)
    (fun e x _ => by fin_cases e <;> simp [two]) feasible).mp equilibrium) g hg

-- Concentrating the unit of demand on route zero costs an extra third, exactly the
-- sum of the squared changes of load multiplied by their respective slopes.
example : two.cost allOnOne - two.cost eqFlow = 1 / 3 ∧
    (∑ e : Fin 2, (if e = 0 then 1 else 2) * (two.edgeFlow allOnOne e - two.edgeFlow eqFlow e)^2) =
      1 / 3 := by
  constructor <;> simp only [cost, loads] <;> norm_num [two, Fin.sum_univ_two, eqFlow, allOnOne]
