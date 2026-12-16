/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PolynomialFermatCongruence

namespace MathlibExtTest.NumberTheory.PolynomialFermatCongruence

-- Forward direction on a prime: the identity holds mod 5 for `a = 2`.
example : ((Polynomial.X : Polynomial (ZMod 5)) + Polynomial.C ((2 : ℤ) : ZMod 5)) ^ 5 =
    Polynomial.X ^ 5 + Polynomial.C ((2 : ℤ) : ZMod 5) := by
  have h := (Nat.prime_iff_polynomial_fermat_congruence 5 2 (by decide) (by decide)).mp
  exact h (by decide)

-- Forward direction with a negative `a`: the identity holds mod 3 for `a = -1`.
example : ((Polynomial.X : Polynomial (ZMod 3)) + Polynomial.C ((-1 : ℤ) : ZMod 3)) ^ 3 =
    Polynomial.X ^ 3 + Polynomial.C ((-1 : ℤ) : ZMod 3) := by
  have h := (Nat.prime_iff_polynomial_fermat_congruence 3 (-1) (by decide) (by decide)).mp
  exact h (by decide)

-- Backward direction on a composite: the identity fails mod 4 for `a = 3`.
example : ¬ ((Polynomial.X : Polynomial (ZMod 4)) + Polynomial.C ((3 : ℤ) : ZMod 4)) ^ 4 =
    Polynomial.X ^ 4 + Polynomial.C ((3 : ℤ) : ZMod 4) := by
  intro hcongr
  have hprime :=
    (Nat.prime_iff_polynomial_fermat_congruence 4 3 (by decide) (by decide)).mpr hcongr
  exact absurd hprime (by decide)

end MathlibExtTest.NumberTheory.PolynomialFermatCongruence
