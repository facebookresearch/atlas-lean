/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 419 tests
-/
module

import MathlibExt.NumberTheory.ErdosProblem419

namespace MathlibExtTest.NumberTheory.ErdosProblem419

open Filter MathlibExt.NumberTheory.ErdosProblem419Wanted

/-- `1` is a limit point of the ratio (the `{1}` case of `limitPointSet`). -/
theorem one_is_limit_point : MapClusterPt (1 : ℝ) atTop factorialDivisorRatio := by
  have h : {x : ℝ | MapClusterPt x atTop factorialDivisorRatio} = limitPointSet :=
    conjecture_holds
  have h1 : (1 : ℝ) ∈ limitPointSet := Set.mem_union_left _ rfl
  have h2 : (1 : ℝ) ∈ {x : ℝ | MapClusterPt x atTop factorialDivisorRatio} :=
    h.symm ▸ h1
  exact h2

/-- `2 = 1 + 1 / 1` is a limit point (the `k = 1` case). -/
theorem two_is_limit_point : MapClusterPt (2 : ℝ) atTop factorialDivisorRatio := by
  have h : {x : ℝ | MapClusterPt x atTop factorialDivisorRatio} = limitPointSet :=
    conjecture_holds
  have h2 : (2 : ℝ) ∈ limitPointSet := by
    have h2eq : (2 : ℝ) = 1 + 1 / ((1 : ℕ) : ℝ) := by norm_num
    rw [h2eq]
    exact Set.mem_union_right _ ⟨1, by norm_num, rfl⟩
  have h3 : (2 : ℝ) ∈ {x : ℝ | MapClusterPt x atTop factorialDivisorRatio} :=
    h.symm ▸ h2
  exact h3

/-- `1 + 1 / 2` is a limit point (the `k = 2` case). -/
theorem one_add_inv_two_is_limit_point :
    MapClusterPt (1 + 1 / (2 : ℝ)) atTop factorialDivisorRatio := by
  have h : {x : ℝ | MapClusterPt x atTop factorialDivisorRatio} = limitPointSet :=
    conjecture_holds
  have h3 : (1 + 1 / (2 : ℝ)) ∈ limitPointSet :=
    Set.mem_union_right _ ⟨2, by norm_num, by norm_num⟩
  have h4 : (1 + 1 / (2 : ℝ)) ∈ {x : ℝ | MapClusterPt x atTop factorialDivisorRatio} :=
    h.symm ▸ h3
  exact h4

/-- `3` is not a limit point of the ratio (outside `limitPointSet`). -/
theorem three_is_not_limit_point :
    ¬ MapClusterPt (3 : ℝ) atTop factorialDivisorRatio := by
  have h : {x : ℝ | MapClusterPt x atTop factorialDivisorRatio} = limitPointSet :=
    conjecture_holds
  have h3 : (3 : ℝ) ∉ limitPointSet := by
    unfold limitPointSet
    simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    push Not
    refine ⟨by norm_num, ?_⟩
    intro k hk heq
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkpos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le zero_lt_one hk1
    have hle : (1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hkpos).mpr hk1
    linarith
  intro hc
  apply h3
  rw [← h]
  exact hc

end MathlibExtTest.NumberTheory.ErdosProblem419
