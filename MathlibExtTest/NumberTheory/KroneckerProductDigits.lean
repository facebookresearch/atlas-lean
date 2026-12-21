/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.KroneckerProductDigits

#print axioms MetaMathlibExt.kronecker_substitution_recovers_prime_field_product_coefficients

open Polynomial MetaMathlibExt

-- Coefficients above degree `d` are discarded.
example : kroneckerLift 0 (X : (ZMod 2)[X]) = 0 := by simp [kroneckerLift]

-- For modulus zero the lift takes absolute values, so `-1` becomes `1`.
example : (kroneckerLift 0 (C (-1 : ZMod 0))).coeff 0 = 1 := by
  simp [kroneckerLift]
