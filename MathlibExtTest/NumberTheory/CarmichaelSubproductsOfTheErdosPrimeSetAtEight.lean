/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CarmichaelSubproductsOfTheErdosPrimeSetAtEight

import Mathlib

example : ∀ p : ℕ, p ∈ ({11, 13, 29, 31, 41, 43, 61, 71, 211, 281, 421} : Finset ℕ) ↔
    p.Prime ∧ 8 < p ∧ p - 1 ∣ 840 :=
  MetaMathlibExt.carmichael_subproducts_of_the_erdos_prime_set_at_eight.2.1
