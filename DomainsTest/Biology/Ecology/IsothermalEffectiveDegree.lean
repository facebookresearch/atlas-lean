/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.IsothermalEffectiveDegree
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the Simpson degree and effective degree of an isothermal graph

* The triangle with weight `1/2` on each edge: its coalescence times are `2` off the diagonal, its
  remeeting times `3`, summing to `3² = 9`; its Simpson degrees and effective degree are `2`,
  computed from the definitions and from the regular-graph theorem.
* A 4-cycle with edge weights `1/4` and `3/4` alternating: each vertex has two neighbours and
  Simpson degree `8/5 < 2`.
* Two disjoint edges of weight `1`: the coalescence-time equations have no solution (two walks on
  different edges never meet), so `coalescenceTime` takes its value `0` there.

Source: B. Allen, G. Lippner and M. A. Nowak, "Evolutionary games on isothermal graphs",
Nat. Commun. 10 (2019) 5107, Eqs. (1), (3), (16), (18) and (19).
-/

namespace DomainsTest.Biology.Ecology.IsothermalEffectiveDegree

open Domains.Biology.Ecology.IsothermalEffectiveDegree effectiveDegree

/-! ### The triangle -/

/-- The triangle with weight `1/2` on each edge. -/
private noncomputable def triangle : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => if (⊤ : SimpleGraph (Fin 3)).Adj i j then ((2 : ℕ) : ℝ)⁻¹ else 0

private theorem triangle_apply (i j : Fin 3) : triangle i j = if i = j then 0 else 1 / 2 := by
  by_cases h : i = j <;> simp [triangle, h]

private theorem triangle_nonneg (i j : Fin 3) : 0 ≤ triangle i j := by
  rw [triangle_apply]
  split_ifs <;> norm_num

private theorem triangle_symm : triangle.IsSymm :=
  Matrix.IsSymm.ext fun i j => by simp only [triangle_apply, eq_comm]

private theorem triangle_row (i : Fin 3) : ∑ j, triangle i j = 1 := by
  fin_cases i <;> simp [Fin.sum_univ_three, triangle_apply] <;> norm_num

private theorem triangle_connected :
    (SimpleGraph.fromRel fun i j => 0 < triangle i j).Connected := by
  have h : (SimpleGraph.fromRel fun i j => 0 < triangle i j) = ⊤ := by
    ext i j
    by_cases hij : i = j <;> simp [SimpleGraph.fromRel_adj, triangle_apply, hij]
  rw [h]
  exact SimpleGraph.connected_top

/-- The coalescence times of the triangle, `2` off the diagonal, by uniqueness. -/
private theorem triangle_coalescenceTime :
    coalescenceTime triangle = fun i j => if i = j then 0 else 2 := by
  refine (((coalescenceTime_spec triangle_nonneg triangle_symm triangle_row
    triangle_connected).1 fun i j => if i = j then 0 else 2).mp
      ⟨fun i => by simp, fun i j hij => ?_⟩).symm
  fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_three, triangle_apply] <;> norm_num

example : coalescenceTime triangle 0 1 = 2 := by simp [triangle_coalescenceTime]

private theorem triangle_remeetingTime (i : Fin 3) : remeetingTime triangle i = 3 := by
  rw [remeetingTime, triangle_coalescenceTime]
  fin_cases i <;> simp [Fin.sum_univ_three, triangle_apply] <;> norm_num

/-- The remeeting times sum to `N² = 9`, computed directly. -/
example : ∑ i, remeetingTime triangle i = 9 := by
  simp only [triangle_remeetingTime, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

private theorem triangle_simpsonDegree (i : Fin 3) : simpsonDegree triangle i = 2 := by
  rw [simpsonDegree]
  fin_cases i <;> simp [Fin.sum_univ_three, triangle_apply] <;> norm_num

/-- The effective degree of the triangle, computed from the definitions. -/
example : effectiveDegree triangle = 2 := by
  rw [effectiveDegree]
  simp only [triangle_remeetingTime, triangle_simpsonDegree, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  norm_num

/-- The same value from the regular-graph theorem: the triangle is the complete graph on three
vertices, which is connected and `2`-regular. -/
example : (∀ i, simpsonDegree triangle i = 2) ∧ effectiveDegree triangle = 2 := by
  simpa using effectiveDegree_of_isRegularOfDegree (⊤ : SimpleGraph (Fin 3))
    (SimpleGraph.IsRegularOfDegree.top (V := Fin 3)) SimpleGraph.connected_top
    (W := triangle) fun i j => by simp [triangle]

/-- The effective degree lies between the extreme Simpson degrees, here both `2`. -/
example : effectiveDegree triangle ∈
    Set.Icc (⨅ i, simpsonDegree triangle i) (⨆ i, simpsonDegree triangle i) :=
  effectiveDegree_mem_Icc triangle_nonneg triangle_symm triangle_row triangle_connected

/-! ### A 4-cycle with unequal weights -/

/-- The 4-cycle `0 - 1 - 2 - 3 - 0` with weights `1/4` on the edges `01`, `23` and `3/4` on the
edges `12`, `30`. -/
private noncomputable def alternating : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1 / 4, 0, 3 / 4; 1 / 4, 0, 3 / 4, 0; 0, 3 / 4, 0, 1 / 4; 3 / 4, 0, 1 / 4, 0]

example : simpsonDegree alternating 0 = 8 / 5 := by
  rw [simpsonDegree]
  simp [alternating, Fin.sum_univ_four]
  norm_num

/-- Vertex `0` has two neighbours, of unequal weights, so its Simpson degree is below `2`. -/
example : simpsonDegree alternating 0 < 2 := by
  have h := (simpsonDegree_le_card (W := alternating) (i := 0)
    (fun j => by fin_cases j <;> norm_num [alternating])
    (by simp [alternating, Fin.sum_univ_four]; norm_num)).2.2.2
  have hcard : (Finset.univ.filter fun j => 0 < alternating 0 j).card = 2 := by
    have : (Finset.univ.filter fun j => 0 < alternating 0 j) = {1, 3} := by
      ext j
      fin_cases j <;> simp [alternating]
    rw [this]
    rfl
  rw [hcard] at h
  refine h fun hall => ?_
  have := hall 1 3 (by simp [alternating]) (by simp [alternating])
  norm_num [alternating] at this

/-! ### Two disjoint edges: the junk value -/

/-- Two disjoint edges `01` and `23` of weight `1`: an isothermal graph that is not connected. -/
private noncomputable def twoEdges : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

/-- The coalescence-time equations of two disjoint edges have no solution: summing the equations
of the four pairs `02`, `03`, `12`, `13` gives `S = 4 + S`. So `coalescenceTime` is `0` there. -/
example : coalescenceTime twoEdges = 0 := by
  have hnone : ¬ ∃ τ, IsCoalescenceTime twoEdges τ := by
    rintro ⟨τ, hτ⟩
    have h02 := hτ.2 0 2 (by decide)
    have h03 := hτ.2 0 3 (by decide)
    have h12 := hτ.2 1 2 (by decide)
    have h13 := hτ.2 1 3 (by decide)
    simp [twoEdges, Fin.sum_univ_four] at h02 h03 h12 h13
    linarith [hτ.symm 1 2, hτ.symm 1 3, hτ.symm 0 2, hτ.symm 0 3, hτ.symm 2 1, hτ.symm 3 1,
      hτ.symm 2 0, hτ.symm 3 0]
  rw [coalescenceTime]
  split
  · next h => exact absurd h.exists hnone
  · rfl

end DomainsTest.Biology.Ecology.IsothermalEffectiveDegree
