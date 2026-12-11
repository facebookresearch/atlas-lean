/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Geometric sums as sums of two squares

Statements from Lorenz Halbeisen, Norbert Hungerbühler,
and Franz Lemmermeyer, "Geometric Sums as Sums of Two
Squares", *INTEGERS* 26 (2026), Article A30
(<https://math.colgate.edu/~integers/vol26.html>).

A prime is *Pythagorean* if it is `2` or congruent to
`1 (mod 4)`; "is the product of Pythagorean primes" is
stated as: every natural prime divisor is Pythagorean.
The geometric sums here are `∑_{j<q} p^{nj}` and their
alternating analogues. For `q = p^k`, these are base-`p`
variants of Corollaries 8 and 11, whose printed formulas
instead use the summand base `q`. The base-`p` version
corresponding to Corollary 11 is derived from Theorem 10,
not the printed base-`q` formula: the latter already fails
for `p = 3, k = 2, n = 1`.
The sign patterns of `phi4pX1` and `phi4pY1` were pinned
by solving `X_1^2 + Y_1^2 = Φ_{4p}(x)` for small primes.

Proposition 1 is stated from the journal text (its
parity conclusions are truncated in the extraction).
Proposition 12 is not stated here. For a prime
`p ≡ 1 (mod 4)` and positive odd `n`, it states that
`∑_{j<p} p^{nj}` is a difference of two integer squares.
Theorem 10 and the base-`p`, prime-power-length variant
derived from it are proved in
`MathlibExt.NumberTheory.GeometricSumsTwoSquares` and
re-exported here.
Theorem 6 is proved in
`MathlibExt.NumberTheory.GeometricSumsTwoSquaresAltBigeomPythagorean`
and re-exported here.
Proposition 2 and Corollary 3 are proved in
`MathlibExt.NumberTheory.GeometricSumsTwoSquaresCyclotomic`,
and Proposition 4 is proved in
`MathlibExt.NumberTheory.GeometricSumsTwoSquaresCyclotomicGeneral`.
The base-`p`, prime-power-length variant of Corollary 8 is proved in
`MathlibExt.NumberTheory.GeometricSumsTwoSquaresPrimePowerAlternating`.
These modules are re-exported here with the existing declaration names.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import MathlibExt.NumberTheory.AlternatingGeometricSumDifferenceOfSquares
public import MathlibExt.NumberTheory.AlternatingPrimeGeometricSum
public import MathlibExt.NumberTheory.GeometricSumsTwoSquares
public import MathlibExt.NumberTheory.GeometricSumsTwoSquaresCyclotomic
public import MathlibExt.NumberTheory.GeometricSumsTwoSquaresCyclotomicGeneral
public import MathlibExt.NumberTheory.GeometricSumsTwoSquaresPrimePowerAlternating
public import MathlibExt.NumberTheory.GeometricSumsTwoSquaresAltBigeomPythagorean

set_option autoImplicit false

@[expose] public section

open Polynomial

namespace MathlibExt.NumberTheory.GeometricSumsTwoSquaresWanted


/-- **Proposition 1**: for an odd prime `p` there are
`X_j, Y_j ∈ ℚ[x]` with
`Φ_{4p} = X_1^2 + Y_1^2 = X_2^2 + p Y_2^2 = X_3^2 - p Y_3^2`,
where `X_1, Y_1, 2X_2, 2Y_2, 2X_3, 2Y_3 ∈ ℤ[x]`; if
`p ≡ 1 (mod 4)` then `X_2, Y_2 ∈ ℤ[x]`, and if
`p ≡ 3 (mod 4)` then `X_3, Y_3 ∈ ℤ[x]`; `X_1, X_2, X_3`
are even and `Y_1` is odd; for `p ≡ 1 (mod 4)`, `Y_2` is
odd and `Y_3` even, and for `p ≡ 3 (mod 4)`, `Y_2` is even
and `Y_3` odd. "In `ℤ[x]`" means integer coefficients;
`f` is even (odd) when `f(-x) = f(x)` (`= -f(x)`).

Source: Lorenz Halbeisen, Norbert Hungerbühler, and
Franz Lemmermeyer, "Geometric Sums as Sums of Two
Squares", INTEGERS 26 (2026), Article A30,
Proposition 1. -/
theorem_wanted cyclotomicFourMul_three_quadratic_forms (p : ℕ) (hp : p.Prime)
    (hp2 : p ≠ 2) :
    ∃ X₁ Y₁ X₂ Y₂ X₃ Y₃ : ℚ[X],
      Polynomial.cyclotomic (4 * p) ℚ = X₁ ^ 2 + Y₁ ^ 2 ∧
      Polynomial.cyclotomic (4 * p) ℚ = X₂ ^ 2 + C (p : ℚ) * Y₂ ^ 2 ∧
      Polynomial.cyclotomic (4 * p) ℚ = X₃ ^ 2 - C (p : ℚ) * Y₃ ^ 2 ∧
      (∀ f ∈ [X₁, Y₁, 2 * X₂, 2 * Y₂, 2 * X₃, 2 * Y₃], ∀ i, ∃ z : ℤ, f.coeff i = z) ∧
      (p % 4 = 1 → ∀ f ∈ [X₂, Y₂], ∀ i, ∃ z : ℤ, f.coeff i = z) ∧
      (p % 4 = 3 → ∀ f ∈ [X₃, Y₃], ∀ i, ∃ z : ℤ, f.coeff i = z) ∧
      (∀ f ∈ [X₁, X₂, X₃], f.comp (-X) = f) ∧ Y₁.comp (-X) = -Y₁ ∧
      (p % 4 = 1 → Y₂.comp (-X) = -Y₂ ∧ Y₃.comp (-X) = Y₃) ∧
      (p % 4 = 3 → Y₂.comp (-X) = Y₂ ∧ Y₃.comp (-X) = -Y₃)

end MathlibExt.NumberTheory.GeometricSumsTwoSquaresWanted
