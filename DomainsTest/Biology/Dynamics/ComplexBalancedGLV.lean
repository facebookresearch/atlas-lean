/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Dynamics.ComplexBalancedGLV

/-! Tests for complex-balanced generalized Lotka–Volterra systems: the complete graph on the unit
vectors of `ℝ³` is weakly reversible and complex balanced at `(1, 1, 1)` for unit weights, so by
`globalStability` the state `(2, 2, 2)` is a steady state; a single edge is not weakly
reversible. -/

open Domains.Biology.Dynamics.ComplexBalancedGLV

namespace DomainsTest.Biology.Dynamics.ComplexBalancedGLV

/-- The E-graph in `ℝ³` whose vertices are the unit vectors, with every edge `(i, j)`, `i ≠ j`. -/
noncomputable def triangle : EGraph 3 (Fin 3) where
  vertex i := Pi.single i 1
  vertex_injective i j h := by
    have := congrFun h i
    by_contra hij
    simp [Ne.symm hij] at this
  edges := Finset.univ.filter fun e => e.1 ≠ e.2
  fst_ne_snd e he := (Finset.mem_filter.1 he).2

/-- Every edge of `triangle` is reversed by another edge. -/
example : triangle.IsWeaklyReversible := by
  intro e he
  refine Relation.ReflTransGen.single ?_
  have hne := (Finset.mem_filter.1 he).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Ne.symm hne⟩

/-- With unit weights, `(1, 1, 1)` is complex balanced: two edges leave and two enter each
vertex. -/
theorem triangle_isComplexBalanced :
    triangle.IsComplexBalanced (fun _ => 1) (fun _ => 1) := by
  intro v
  simp only [Real.one_rpow, Finset.prod_const_one, mul_one, Finset.sum_const, nsmul_eq_mul]
  congr 1
  revert v
  decide

/-- By `globalStability`, `(2, 2, 2)` is a steady state: `log 2 · (1, 1, 1)` is orthogonal to the
edge vectors `eⱼ - eᵢ`. -/
example : triangle.glvField (fun _ => 1) 1 (fun _ => 2) = 0 := by
  have h1 := (globalStability (G := triangle) (κ := fun _ => 1) (fun _ _ => one_pos)
    (xstar := fun _ => 1) (fun _ => one_pos) triangle_isComplexBalanced).1
  rw [h1 (fun _ => 2) fun _ => two_pos]
  intro v hv
  simp only [Real.log_one, sub_zero]
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨e, -, rfl⟩ := hv
    change (fun _ => Real.log 2) ⬝ᵥ (Pi.single e.2 1 - Pi.single e.1 1) = 0
    rw [dotProduct_sub, dotProduct_single, dotProduct_single, sub_self]
  | zero => exact dotProduct_zero _
  | add u w _ _ hu hw => rw [dotProduct_add, hu, hw, add_zero]
  | smul c u _ hu => rw [dotProduct_smul, hu, smul_zero]

/-- The E-graph in `ℝ²` with the single edge `(1, 0) → (0, 1)`. -/
noncomputable def oneEdge : EGraph 2 (Fin 2) where
  vertex i := Pi.single i 1
  vertex_injective i j h := by
    have := congrFun h i
    by_contra hij
    simp [Ne.symm hij] at this
  edges := {(0, 1)}
  fst_ne_snd e he := by
    rw [Finset.mem_singleton.1 he]
    decide

/-- A single edge lies on no directed cycle. -/
example : ¬ oneEdge.IsWeaklyReversible := by
  intro h
  have hpath := h (0, 1) (Finset.mem_singleton_self _)
  rcases Relation.ReflTransGen.cases_head hpath with h10 | ⟨c, hc, -⟩
  · exact absurd h10 (by decide)
  · have : ((1 : Fin 2), c) = (0, 1) := Finset.mem_singleton.1 hc
    simp [Prod.ext_iff] at this

end DomainsTest.Biology.Dynamics.ComplexBalancedGLV
