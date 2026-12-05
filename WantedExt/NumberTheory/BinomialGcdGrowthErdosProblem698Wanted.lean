/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Common divisors of binomial coefficients (Erdős Problem 698)

Erdős Problem 698: is there some `h(n) → ∞` such that for all `2 ≤ i < j ≤ n / 2`, `gcd(C(n, i),
C(n, j)) ≥ h(n)`?
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import MathlibExt.NumberTheory.BinomialGcdGrowth
