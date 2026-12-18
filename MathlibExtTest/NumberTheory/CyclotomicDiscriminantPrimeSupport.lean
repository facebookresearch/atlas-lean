/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CyclotomicDiscriminantPrimeSupport

open MetaMathlibExt NumberField

example (K : Type*) [Field K] [NumberField K] [IsCyclotomicExtension {12} ℚ K] :
    (3 : ℤ) ∣ NumberField.discr K :=
  (cyclotomic_discriminant_prime_support (n := 12) (by decide) (Or.inr (by decide))
    Nat.prime_three K).mpr (by decide)
