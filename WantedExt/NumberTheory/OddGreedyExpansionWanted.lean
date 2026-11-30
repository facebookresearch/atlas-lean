/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Rational numbers with two-term odd greedy expansion

Statements from Joel Louwsma and Joseph Martino,
"Rational Numbers with Two-Term Odd Greedy Expansion",
*INTEGERS* 25 (2025), Article A46
(<https://math.colgate.edu/~integers/vol25.html>).

The odd greedy expansion of a positive rational is its
greedy Egyptian expansion using only odd denominators;
its first denominator is the odd greedy choice
`MetaMathlibExt.IsOddGreedyChoice` (shared with the odd
greedy expansion termination conjecture). Lemma 2's
characterization was verified against this definition
for `n, d < 60`. Theorem 3 and Corollary 5 were checked
by brute force against the odd greedy algorithm for
reduced fractions with numerator at most 30 and
denominator at most 1500.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.OddGreedyChoice
public import MathlibExt.NumberTheory.OddGreedyExpansion
public import MathlibExt.NumberTheory.OddGreedyExpansionTwoTerms

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.OddGreedyExpansionWanted

/-- **Corollary 5**: a positive fraction `a / b` in reduced form has a two-term odd
greedy expansion if and only if `a` is even and
`b = a (∏_{p ∣ r} p^{⌈v_p(r)/2⌉}) (1 + 2t) - r` for a positive integer `r < 2a`
coprime to `2a` and a nonnegative integer `t`.

"Two terms" is as in Theorem 3; `⌈v_p(r)/2⌉` is written `(v_p(r) + 1) / 2` in `ℕ`.
Positivity of `a` and `b` is not assumed: both sides fail when `a = 0` or `b = 0`.

Source: Joel Louwsma and Joseph Martino, *Rational Numbers with Two-Term Odd Greedy
Expansion*, INTEGERS 25 (2025), Article A46, Corollary 5 (`integers-2025-A46-cor-5`). -/
theorem_wanted twoTermOddGreedy_reduced_iff (a b : ℕ) (hab : Nat.Coprime a b) :
    (∃ x₁ x₂ : ℕ, MetaMathlibExt.IsOddGreedyChoice ((a : ℚ) / (b : ℚ)) x₁ ∧
        MetaMathlibExt.IsOddGreedyChoice ((a : ℚ) / (b : ℚ) - 1 / (x₁ : ℚ)) x₂ ∧
          (a : ℚ) / (b : ℚ) - 1 / (x₁ : ℚ) - 1 / (x₂ : ℚ) = 0) ↔
      Even a ∧ ∃ r t : ℕ, 0 < r ∧ r < 2 * a ∧ Nat.Coprime r (2 * a) ∧
        (b : ℤ) = ((a * (∏ p ∈ r.primeFactors, p ^ ((padicValNat p r + 1) / 2)) *
          (1 + 2 * t) : ℕ) : ℤ) - (r : ℤ)

end MathlibExt.NumberTheory.OddGreedyExpansionWanted
