/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.SeparabilityGcdDerivative

/-!
# Tests for separability and the formal derivative

The criterion applies in Mathlib's splitting field of any nonzero polynomial; for `X`, whose
derivative is `1`, the greatest common divisor is `1` and the single root is simple.
-/

namespace MathlibExtTest.FieldTheory.SeparabilityGcdDerivative

open MetaMathlibExt Polynomial

example (F : Type*) [Field F] [DecidableEq F] (f : F[X]) (hf : f ≠ 0) :
    (f.aroots (SplittingField f)).Nodup ↔
      normalize (EuclideanDomain.gcd f (derivative f)) = 1 :=
  nodup_aroots_iff_normalize_gcd_derivative_eq_one F (SplittingField f) f hf

example (F : Type*) [Field F] [DecidableEq F] :
    ((X : F[X]).aroots (SplittingField (X : F[X]))).Nodup := by
  rw [nodup_aroots_iff_normalize_gcd_derivative_eq_one F _ X X_ne_zero, derivative_X]
  exact normalize_eq_one.mpr (EuclideanDomain.gcd_isUnit_iff.mpr isCoprime_one_right)

end MathlibExtTest.FieldTheory.SeparabilityGcdDerivative
