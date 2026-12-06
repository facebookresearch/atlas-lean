/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.NumberTheory.BinomialGcdGrowth

open MathlibExt.NumberTheory.BinomialGcdGrowthErdosProblem698Wanted

-- For any desired bound, all sufficiently large rows satisfy it simultaneously.
example (k : ℕ) : ∃ N : ℕ, ∀ n i j : ℕ, N ≤ n → 2 ≤ i → i < j → 2 * j ≤ n →
    k ≤ Nat.gcd (n.choose i) (n.choose j) := by
  obtain ⟨h, hh, hbound⟩ := binomialGcdLowerBoundTendsToInfinity_holds
  obtain ⟨N, hN⟩ := Filter.tendsto_atTop_atTop.mp hh k
  exact ⟨N, fun n i j hn hi hij hj => (hN n hn).trans (hbound n i j hi hij hj)⟩

-- The first row satisfying the index restrictions has coefficients 15 and 20.
example : ∃ h : ℕ → ℕ, Filter.Tendsto h Filter.atTop Filter.atTop ∧ h 6 ≤ 5 := by
  obtain ⟨h, hh, hbound⟩ := binomialGcdLowerBoundTendsToInfinity_holds
  refine ⟨h, hh, ?_⟩
  simpa only [show Nat.gcd (Nat.choose 6 2) (Nat.choose 6 3) = 5 by decide] using
    hbound 6 2 3 (by decide) (by decide) (by decide)
