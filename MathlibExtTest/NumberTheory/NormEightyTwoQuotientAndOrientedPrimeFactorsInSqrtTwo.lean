/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.NormEightyTwoQuotientAndOrientedPrimeFactorsInSqrtTwo

open MetaMathlibExt Ideal

example : ∃ e : Zsqrtd 2 ⧸ span {(⟨4,7⟩ : Zsqrtd 2)} ≃+* ZMod 82,
    e (Ideal.Quotient.mk _ (⟨0,1⟩ : Zsqrtd 2)) = 58 :=
  norm_eighty_two_quotient_and_oriented_prime_factors_in_sqrt_two.1
