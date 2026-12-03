/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RingTheory.Ideal.AbsNormCountMultiplicative
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Tests for the multiplicativity of the number of ideals of a given norm
-/

@[expose] public section

namespace MathlibExtTest.RingTheory.Ideal.AbsNormCountMultiplicative

open NumberField

/-- In the ring of integers of a number field, the number of ideals of norm `6` is the product of
the numbers of ideals of norm `2` and of norm `3`. -/
example (K : Type) [Field K] [NumberField K] :
    Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 2 * 3} =
      Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 2} *
        Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 3} :=
  Ideal.natCard_absNorm_eq_mul_of_coprime (by norm_num)

end MathlibExtTest.RingTheory.Ideal.AbsNormCountMultiplicative
