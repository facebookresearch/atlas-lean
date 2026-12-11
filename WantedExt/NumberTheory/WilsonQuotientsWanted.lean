/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Quotients of a more general theorem of Wilson

Statements from Ivan V. Morozov, "On Quotients of a More General
Theorem of Wilson", *INTEGERS* 25 (2025), Article A93
(<https://math.colgate.edu/~integers/z93/z93.pdf>).

Non-composite means `1` or prime.  Congruences for the rational
numbers `Z` and `Z+` are stated through the integer values whose
existence is asserted in the corresponding integrality theorems;
Theorem 6 is stated in the usual rational form that the numerator
of the difference is divisible by `p`.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Harmonic.Defs
public import MathlibExt.NumberTheory.WilsonQuotientPrimality
public import MathlibExt.NumberTheory.WilsonQuotients
public import MathlibExt.NumberTheory.WilsonQuotientBernoulliHarmonic
public import MathlibExt.NumberTheory.WilsonQuotientsExistsIntEqWilsonQuotientZPlusTwoMulAndModEq
public import MathlibExt.NumberTheory.WilsonQuotientsExistsNatEqWilsonQuotientZPlusIff
public import MathlibExt.NumberTheory.WilsonQuotientsExistsIntEqWilsonQuotientZAndModEq

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.WilsonQuotientsWanted

/-- **The Wilson quotient sum is an integer.** For every natural number $n \ge 1$, Morozov's
Wilson quotient sum $Z(n)$ is an integer.

Source: Ivan V. Morozov, "On Quotients of a More General
Theorem of Wilson", Theorem 1. -/
theorem_wanted exists_int_eq_wilsonQuotientZ
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ z : ℤ, (z : ℚ) = wilsonQuotientZ n

end MathlibExt.NumberTheory.WilsonQuotientsWanted
