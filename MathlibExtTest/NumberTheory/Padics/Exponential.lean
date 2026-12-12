/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Padics.Exponential

open Filter NormedSpace
open scoped Topology

-- At p = 2 the boundary point 2 does not belong to the convergence disc.
example : ¬ Tendsto (fun n : ℕ => (2 : ℚ_[2]) ^ n / n.factorial) atTop (𝓝 0) := by
  rw [Padic.tendsto_exp_term_zero_iff]
  have h : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
  norm_num [h]

-- The point 4 lies strictly inside the disc.
example : HasSum (fun n : ℕ => (4 : ℚ_[2]) ^ n / n.factorial) (exp (4 : ℚ_[2])) := by
  apply (Padic.exp_open_subgroups 2 ℚ_[2]).1
  have h : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 2)
  rw [show (4 : ℚ_[2]) = 2 ^ 2 by norm_num, norm_pow, h]
  norm_num

#print axioms Padic.exp_open_subgroups
#print axioms Padic.tendsto_exp_term_zero_iff
