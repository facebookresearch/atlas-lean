/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CentralBinomialPrimeBands

open MetaMathlibExt

example : (11 : ℕ).centralBinom.factorization 7 = 1 :=
  (central_binom_large_prime_exponent (n := 11) (by decide : Nat.Prime 7) (by decide))

example : (10 : ℕ).centralBinom.factorization 7 = 0 :=
  (central_binom_large_prime_exponent (n := 10) (by decide : Nat.Prime 7) (by decide))
