/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReciprocalFactorialPowers

-- No rational equals the squared-factorial reciprocal series, including its n=0 term.
example (q : ℚ) : (∑' n : ℕ, (1 : ℝ) / (n.factorial : ℝ) ^ 2) ≠ q :=
  (irrational_tsum_one_div_factorial_pow (k := 2) (by decide)).ne_rat q
