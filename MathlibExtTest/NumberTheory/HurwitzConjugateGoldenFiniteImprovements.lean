/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HurwitzConjugateGoldenFiniteImprovements

open MetaMathlibExt Real

example : {r : ℚ | |goldenConj - r| < (1 / 3 : ℝ) / (r.den : ℝ) ^ 2}.Finite := by
  apply hurwitz_conjugate_golden_finite_improvements _ (by norm_num)
  have h : √(5 : ℝ) < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  apply (lt_div_iff₀ (by positivity)).mpr; linarith
