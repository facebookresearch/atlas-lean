/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.GaussPrimitiveRoots
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace MathlibExt.NumberTheory.AKS

open MathlibExt.NumberTheory.GaussPrimitiveRoots

/-- For every integer `n ≥ 2`, there is a positive integer `r` at most
`max {3, ⌈(log₂ n)^5⌉}` that is coprime to `n` and for which the multiplicative
order of `n` modulo `r` is strictly greater than `(log₂ n)^2`.

Positive integers are represented by natural numbers, `log₂` is the real-valued
base-two logarithm, and the ceiling is taken after the fifth power.

Source: M. Agrawal, N. Kayal and N. Saxena, "PRIMES is in P",
*Annals of Mathematics* 160(2), 2004, Lemma 4.3. -/
theorem_wanted exists_small_modulus_large_order (n : ℕ) (hn : 2 ≤ n) :
    ∃ r : ℕ, 0 < r ∧
      r ≤ max 3 (Nat.ceil ((Real.logb 2 (n : ℝ)) ^ 5)) ∧
      Nat.Coprime r n ∧
      (Real.logb 2 (n : ℝ)) ^ 2 < (mulOrdMod r n : ℝ)

end MathlibExt.NumberTheory.AKS

end
