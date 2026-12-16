/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IrrationalIncrements

example : Real.UniformlyDistributedModOne (fun n : ℕ ↦ (n : ℝ) * √2) :=
  (Real.uniformlyDistributedModOne_nat_mul_iff _).mpr irrational_sqrt_two

-- A rational step, although not necessarily integral, cannot give uniform distribution.
example : ¬Real.UniformlyDistributedModOne (fun n : ℕ ↦ (n : ℝ) * (1 / 3)) := by
  rw [Real.uniformlyDistributedModOne_nat_mul_iff]
  exact fun h ↦ h.ne_rational 1 3 (by norm_num)

-- A quadratic with a nonzero constant term and a rational linear coefficient.
example : Real.UniformlyDistributedModOne (fun n : ℕ ↦ √2 * n ^ 2 + (3 : ℝ) * n + 1 / 2) :=
  Real.uniformlyDistributedModOne_quadratic irrational_sqrt_two 3 (1 / 2)
