/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.FieldTheory.Finite.XPowCardPowSubXFactorization

/-!
# Tests for the factorization of `X ^ p ^ n - X`

`X` is monic irreducible of degree `1`, which divides every `n`, so it divides `X ^ 2 ^ 3 - X`
over `ZMod 2` exactly once.
-/

namespace MathlibExtTest.FieldTheory.Finite.XPowCardPowSubXFactorization

open MetaMathlibExt Polynomial

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

example : (X : (ZMod 2)[X]) ∣ X ^ 2 ^ 3 - X ∧ ¬ (X : (ZMod 2)[X]) ^ 2 ∣ X ^ 2 ^ 3 - X := by
  obtain ⟨h1, h2⟩ := dvd_X_pow_prime_pow_sub_X_iff_and_not_sq_dvd 2 3 (by norm_num) X monic_X
    irreducible_X
  exact ⟨h1.mpr (by simp), h2⟩

end MathlibExtTest.FieldTheory.Finite.XPowCardPowSubXFactorization
