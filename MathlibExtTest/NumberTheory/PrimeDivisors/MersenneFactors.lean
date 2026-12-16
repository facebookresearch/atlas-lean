/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PrimeDivisors.MersenneFactors

-- Both allowed classes modulo eight occur among the factors of 2047.
example : orderOf (2 : ZMod 23) = 11 ∧ orderOf (2 : ZMod 89) = 11 :=
  ⟨(Nat.mersenne_prime_divisor_restrictions (by decide) (by decide) (by decide) (by decide)).1,
   (Nat.mersenne_prime_divisor_restrictions (by decide) (by decide) (by decide) (by decide)).1⟩
