/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Numerical.SummableKernelEquilibrium
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

open Filter Topology Function

private def columns (_ j : ℕ) : ℕ := j
private def weights (_ _ : ℕ) : ℝ := 1
private noncomputable def ceiling (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ j

private theorem ceiling_nonneg (j : ℕ) : 0 ≤ ceiling j := by
  unfold ceiling
  positivity

private theorem weighted_sum (i : ℕ) : Summable (fun j ↦ weights i j * ceiling (columns i j)) := by
  simpa only [weights, columns, one_mul, ceiling] using
    (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))

-- Every row uses all coordinates with positive weights, but the weights alone do not sum.
example (i : ℕ) : (∀ j, 0 < weights i j) ∧ ¬ Summable (weights i) := by
  refine ⟨fun _ ↦ zero_lt_one, ?_⟩
  change ¬ Summable (fun _ : ℕ ↦ (1 : ℝ))
  rw [summable_const_iff]
  norm_num

-- The weighted envelope has finite mass and is itself the greatest fixed state.
example (i : ℕ) :
    Tendsto (fun n ↦ ((summableKernelStep columns weights ceiling)^[n]) ceiling i)
      atTop (𝓝 (ceiling i)) := by
  have fixed_ceiling (j : ℕ) : summableKernelStep columns weights ceiling ceiling j = ceiling j := by
    rw [summableKernelStep_apply]
    simp only [weights, columns, one_mul]
    have total : (∑' a, ceiling a) = 2 := by
      unfold ceiling
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    rw [total]
    apply min_eq_left
    change (1 / 2 : ℝ) ^ j ≤ 2
    exact (pow_le_one₀ (by norm_num) (by norm_num)).trans (by norm_num)
  obtain ⟨u, bound, _, limit, greatest⟩ := exists_greatest_summable_kernel_equilibrium
    columns weights ceiling (fun _ _ ↦ zero_le_one) ceiling_nonneg weighted_sum
  have below := greatest ceiling (fun j ↦ ⟨ceiling_nonneg j, le_rfl⟩)
    (fun j ↦ (fixed_ceiling j).symm.le) i
  have equal : u i = ceiling i := le_antisymm (bound i).2 below
  simpa only [equal] using limit i
