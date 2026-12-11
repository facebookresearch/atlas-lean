/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.HallSubgroupPrimeSetIntersectionPiNumber

open MathlibExt.GroupTheory.HallSubgroupPrimeSetIntersectionKourovka18Problem38Wanted

-- `1` has no prime divisors, so it is a `π`-number for every `π`.
example (π : Set ℕ) : IsPiNumber π 1 :=
  fun p hp h => absurd hp (by rw [Nat.dvd_one.mp h]; exact Nat.not_prime_one)

-- A prime that is a `π`-number lies in `π`.
example (π : Set ℕ) {p : ℕ} (hp : p.Prime) (h : IsPiNumber π p) : p ∈ π :=
  h p hp dvd_rfl
