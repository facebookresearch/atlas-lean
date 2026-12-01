/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Percolation.PlanarFirstPassage
import Mathlib.Tactic.NormNum

/-! Concrete checks for walking costs, passage time, coordinate rounding and the limit shape. -/

open ProbabilityTheory.PlanarFirstPassage
open scoped Sym2

private def east : Vertex := fun i => if i = 0 then 1 else 0

private theorem adj_east : (StatMech.Lattice.hypercubicLattice 2).Adj 0 east := by
  rw [StatMech.Lattice.hypercubicLattice_adj, Fin.sum_univ_two]
  norm_num [east]

/-- Going east and returning across the same unoriented edge pays its weight twice. -/
example : walkCost (fun _ => 3)
    (.cons adj_east (.cons adj_east.symm SimpleGraph.Walk.nil)) = 6 := by
  rw [walkCost_cons, walkCost_cons, walkCost_nil]
  norm_num

private theorem cost_three_le_of_ne {x y : Vertex} (p : Walk x y) (hxy : x ≠ y) :
    3 ≤ walkCost (fun _ => 3) p := by
  cases p with
  | nil => exact (hxy rfl).elim
  | cons e q =>
    rw [walkCost_cons]
    exact le_add_of_nonneg_right (walkCost_nonneg _ (fun _ => by norm_num) q)

/-- With constant cost three, the time to an adjacent site is exactly three. -/
example : passageTime (fun _ => 3) 0 east = 3 := by
  apply le_antisymm
  · have h := passageTime_le_walkCost (fun _ => 3) (fun _ => by norm_num)
      (.cons adj_east SimpleGraph.Walk.nil)
    simpa [walkCost_cons] using h
  · refine le_passageTime _ _ _ (fun p => cost_three_le_of_ne p ?_)
    intro h
    have h0 := congrFun h (0 : Fin 2)
    norm_num [east] at h0

/-- In particular, the diagonal is zero even when every edge has positive cost. -/
example : passageTime (fun _ => 3) east east = 0 :=
  passageTime_self _ (fun _ => by norm_num) _

/-- Floor rounding of a negative fractional coordinate rounds away from zero. -/
example : latticeFloor (WithLp.toLp 2 (fun _ : Fin 2 => (-1 / 2 : ℝ))) 0 = -1 := by
  rw [latticeFloor_apply, Int.floor_eq_iff]
  norm_num

/-- The origin belongs to the limit shape of any time constant. -/
example (μ : Seminorm ℝ Plane) : 0 ∈ limitShape μ := by
  simp
