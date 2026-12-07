/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinConvolutionIdentityGamma1

/-! Tests for `MathlibExt.NumberTheory.ModularForms.RankinConvolutionIdentityGamma1`. -/

namespace RankinConvolutionIdentityGamma1Test

#check @MetaMathlibExt.RankinGamma1.rankin_identity_of_one_lt_re

open MetaMathlibExt MetaMathlibExt.RankinGamma1

-- The zero form: the invariance holds, and the Petersson-type integral and the Epstein integrals
-- vanish.
example (N : ℕ) (k : ℤ) : RankinInvariant N k 0 0 := fun _ _ _ => by simp

example (N : ℕ) (k : ℤ) (g : UpperHalfPlane → ℂ) : rankinPetersson N k 0 g = 0 := by
  simp [rankinPetersson]

example (N : ℕ) (k : ℤ) (g : UpperHalfPlane → ℂ) (d : ℕ) (s : ℂ) :
    rankinEpsteinIntegral N k 0 g d s = 0 := by
  simp [rankinEpsteinIntegral, rankinEpsteinIntegrand]

end RankinConvolutionIdentityGamma1Test
