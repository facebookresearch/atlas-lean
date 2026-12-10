/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.IndependentConeSupport
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.Convex.LPBasic Finset Matrix

namespace MathlibExtTest.Analysis.Convex.IndependentConeSupport

-- Two duplicate columns, one zero column with positive input weight, and an unused nonzero
-- column. Only one of the duplicate indices can remain; the unused column must not enter.
private def A : Matrix Unit (Fin 4) ℝ := fun _ => ![1, 1, 0, 2]
private def x : Fin 4 → ℝ := ![1, 2, 7, 0]

example : ∃ J : Finset (Fin 4), (J = {0} ∨ J = {1}) ∧
    ∃! u : J → ℝ, ∑ i, u i • A.col i = fun _ => 3 := by
  have hx : 0 ≤ x := by intro j; fin_cases j <;> norm_num [x]
  have hAx : A *ᵥ x = fun _ => 3 := by ext; norm_num [A, x, mulVec, dotProduct, Fin.sum_univ_succ]
  obtain ⟨J, hJ, hli, h0, u, _, hu, huniq⟩ := exists_independent_positive_column_support A hx hAx
  have hn : J.Nonempty := nonempty_iff_ne_empty.mpr fun he => by
    have h := congrFun (h0.mp he) ()
    norm_num at h
  have h₂ : (2 : Fin 4) ∉ J := fun h => hli.ne_zero ⟨2, h⟩ (by ext; norm_num [A])
  have h₃ : (3 : Fin 4) ∉ J := fun h => by simpa [x] using hJ 3 h
  have hd (ha : (0 : Fin 4) ∈ J) (hb : (1 : Fin 4) ∈ J) : False := by
    have h := hli.injective (a₁ := ⟨0, ha⟩) (a₂ := ⟨1, hb⟩) (by ext; norm_num [A])
    exact (by decide : (0 : Fin 4) ≠ 1) (congrArg Subtype.val h)
  refine ⟨J, ?_, u, hu, huniq⟩
  by_cases ha : (0 : Fin 4) ∈ J
  · have hb : (1 : Fin 4) ∉ J := hd ha
    left; ext i; fin_cases i <;> simp [ha, hb, h₂, h₃]
  · right
    obtain ⟨j, hj⟩ := hn
    have hb : (1 : Fin 4) ∈ J := by fin_cases j <;> simp_all
    ext i; fin_cases i <;> simp [ha, hb, h₂, h₃]

-- A zero target may come from cancellation of positive weights, not just from zero inputs.
example : ∃ J : Finset Bool, J = ∅ ∧
    ∃! u : J → ℝ, ∑ j, u j • (if (j : Bool) then (1 : ℝ) else -1) = 0 := by
  let a (j : Bool) : ℝ := if j then 1 else -1
  have hs : ∑ j, (1 : ℝ) • a j = 0 := by norm_num [a]
  obtain ⟨J, _, _, hJ, u, _, hu, huniq⟩ :=
    exists_independent_positive_support a (x := fun _ => 1) (fun _ => zero_le_one) hs
  exact ⟨J, hJ.mpr rfl, u, hu, huniq⟩

end MathlibExtTest.Analysis.Convex.IndependentConeSupport
