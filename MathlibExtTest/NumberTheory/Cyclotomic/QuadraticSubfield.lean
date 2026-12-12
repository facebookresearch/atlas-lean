/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Cyclotomic.QuadraticSubfield

open CyclotomicField

-- The sign differs in the two odd residue classes modulo four.
example : ∃ x : CyclotomicField 5 ℚ, x ^ 2 = 5 := by
  simpa using exists_sq_eq_signed_prime 5 (by decide) (by decide)

example : ∃ x : CyclotomicField 7 ℚ, x ^ 2 = -7 := by
  convert exists_sq_eq_signed_prime 7 (by decide) (by decide) using 3
  norm_num

#print axioms CyclotomicField.exists_sq_eq_signed_prime
#print axioms CyclotomicField.adjoin_eq_quadratic_subfield
