/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Minpoly.ScalarMultiple

open Module Polynomial

namespace MathlibExtTest.LinearAlgebra.Minpoly.ScalarMultiple

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (T : End K V) {c : K}

-- Recover the textbook's substitution formula at an arbitrary argument, over a finite field too.
example (hc : c ≠ 0) (z : K) :
    (minpoly K (c • T)).eval z = c ^ (minpoly K T).natDegree * (minpoly K T).eval (z / c) := by
  rw [T.minpoly_smul_of_ne_zero hc]
  simpa only [mul_comm c (z / c), div_mul_cancel₀ z hc] using
    (minpoly K T).scaleRoots_eval_mul (z / c) c

-- A pair of linear factors transforms with the same multiplicities, even if the roots coincide.
example (hc : c ≠ 0) (a b : K) (hT : minpoly K T = (X - C a) * (X - C b)) :
    minpoly K (c • T) = (X - C (a * c)) * (X - C (b * c)) := by
  rw [T.minpoly_smul_of_ne_zero hc, hT, mul_scaleRoots_of_noZeroDivisors,
    X_sub_C_scaleRoots, X_sub_C_scaleRoots]

end MathlibExtTest.LinearAlgebra.Minpoly.ScalarMultiple
