/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.DerivativeCluster
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

open Set Filter Topology Real

-- Prescribe the secants at 1/(n+1) from the left endpoint.
example : ∃ v : ℕ → ℝ, ∀ n, v n ∈ Ioo 0 1 ∧
    deriv id (v n) = slope id 0 (1 / ((n : ℝ) + 1)) := by
  let z (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hz (n : ℕ) : z n ∈ Icc (0 : ℝ) 1 ∧ z n ≠ 0 := by
    have hp : 0 < z n := by dsimp [z]; positivity
    refine ⟨⟨hp.le, (div_le_one (by positivity)).mpr (by simp)⟩, hp.ne'⟩
  obtain ⟨v, hv, _⟩ := exists_seq_deriv_eq_slope_tendsto (f := id) differentiableOn_id
    (by simp : (0 : ℝ) ∈ Icc 0 1) z hz tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨v, fun n => ⟨(hv n).1, (hv n).2.2.2⟩⟩

-- At the right endpoint the witness lies strictly to its left.
example : ∃ v : ℕ → ℝ, (∀ n, v n < 1) ∧ Tendsto v atTop (𝓝 1) ∧
    Tendsto (fun n => deriv id (v n)) atTop (𝓝 (derivWithin id (Icc 0 1) 1)) := by
  obtain ⟨v, hv, ht, hd⟩ := exists_seq_tendsto_derivWithin_Icc (f := id)
    (zero_lt_one : (0 : ℝ) < 1) differentiableOn_id (c := 1) (by simp)
  exact ⟨v, fun n => (hv n).1.2, ht, hd⟩

example : derivWithin (fun x : ℝ => x ^ 2) (Icc (-1) 1) 0 ∈
    closure (deriv (fun x : ℝ => x ^ 2) '' (Ioo (-1) 1 \ {0})) := by
  apply derivWithin_mem_closure_image_deriv (by norm_num) (by fun_prop) (by simp)
