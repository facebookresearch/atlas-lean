/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HarmonicLeadingDigit

open MathlibExt.NumberTheory

-- 22 has leading base-three digit 2; H₂ has numerator 3, so 9 cancels from the denominator.
example : ¬ 3^2 ∣ (harmonic 22).den :=
  (harmonic_den_prime_pow_missing_iff (by decide : Nat.Prime 3) (by decide : 0 < 2) (by decide)).2
    (by decide +kernel)

#print axioms harmonic_den_prime_pow_missing_iff
