/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PolynomialLucasRecursion

open Finset Polynomial

-- The constant coefficient has only the t = 0 summand.
example (f : ℤ[X]) (n : ℕ) : (f ^ n).coeff 0 ≡
    (f ^ (n / 3)).coeff 0 * (f ^ (n % 3)).coeff 0 [ZMOD 3] := by
  simpa using f.coeff_pow_modEq_lucas Nat.prime_three n 0
