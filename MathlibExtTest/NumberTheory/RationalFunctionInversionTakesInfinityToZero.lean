/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RationalFunctionInversionTakesInfinityToZero

open MetaMathlibExt Polynomial WithZero
open scoped Polynomial

open Classical in
example (k : Type*) [Field k] :
    (idealX k).valuation (RatFunc k) (aeval (RatFunc.X⁻¹ : RatFunc k) ((X : k[X]) ^ 3) /
      aeval (RatFunc.X⁻¹ : RatFunc k) (1 : k[X])) = exp (3 : ℤ) := by
  obtain ⟨_,_,_,H⟩ := rational_function_inversion_takes_infinity_to_zero k
  have E := H ((X : k[X]) ^ 3) 1 (pow_ne_zero _ X_ne_zero) one_ne_zero
  simp only [natDegree_pow,natDegree_X,mul_one,natDegree_one,Nat.cast_zero,sub_zero] at E
  exact E
