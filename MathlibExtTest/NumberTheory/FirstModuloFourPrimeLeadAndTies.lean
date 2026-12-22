/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FirstModuloFourPrimeLeadAndTies

import Mathlib

open Finset

example (x : ℕ) (lo : 0 < x) (hi : x ≤ 30000) :
    Nat.primeCountingMod x 4 3 < Nat.primeCountingMod x 4 1 ↔ x = 26861 ∨ x = 26862 := by
  have e := MetaMathlibExt.first_modulo_four_prime_lead_and_ties.1
  have h := Finset.ext_iff.mp e x
  simpa [mem_filter, mem_range, lo, show x < 30001 by omega] using h

example : (Nat.primeCountingMod 26860 4 1, Nat.primeCountingMod 26860 4 3) = (1472, 1472) :=
  MetaMathlibExt.first_modulo_four_prime_lead_and_ties.2.2.2.2.1
