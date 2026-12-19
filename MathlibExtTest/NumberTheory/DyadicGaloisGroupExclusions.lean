/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DyadicGaloisGroupExclusions

#print axioms MathlibExt.NumberTheory.dyadic_galois_group_ne_c2_pow_four_and_c4_pow_three

example (L : Type*) [Field L] [Algebra ℚ_[2] L] [FiniteDimensional ℚ_[2] L] [IsGalois ℚ_[2] L]
    (e : Gal(L/ℚ_[2]) ≃* Multiplicative (Fin 3 → ZMod 4)) : False :=
  (MathlibExt.NumberTheory.dyadic_galois_group_ne_c2_pow_four_and_c4_pow_three L).2.false e
