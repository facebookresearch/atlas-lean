/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteSumsFibLucasGenocchiSums
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace MathlibExt.NumberTheory.FiniteSumsFibLucasWanted

-- The restored correction term is essential already at degree one.
example : genLucasCoeff 1 = Real.sqrt 5 - 5 := by
  rw [genLucasCoeff_eq]
  simp only [pow_one]
  unfold fibBeta
  have h : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

example : ∑ n ∈ Finset.range 1,
    (2 / Real.sqrt 5) ^ n * (Nat.choose 0 n : ℝ) * genLucasCoeff n = 2 * Real.sqrt 5 := by
  simpa using sum_genLucasCoeff_weighted 0

#print axioms sum_genLucasCoeff_weighted
#print axioms sum_genocchi_lucas_add

end MathlibExt.NumberTheory.FiniteSumsFibLucasWanted
