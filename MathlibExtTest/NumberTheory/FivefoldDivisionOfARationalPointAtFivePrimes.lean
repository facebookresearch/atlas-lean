/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FivefoldDivisionOfARationalPointAtFivePrimes

import Mathlib

open MetaMathlibExt

example : ∃ n : ℕ, n = 100 := by
  have h : Fact (Nat.Prime 101) := ⟨by decide⟩
  obtain ⟨_, eqn, _⟩ := @fivefold_division_of_a_rational_point_at_five_primes 1 h
  exact ⟨_, eqn⟩
