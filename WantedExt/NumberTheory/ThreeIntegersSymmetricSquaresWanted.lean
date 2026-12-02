/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Three integers whose symmetric functions are squares

Source: Ajai Choudhry, *Three Integers Whose Sum, Product, and the Sum of the
Products of the Integers, Taken Two at a Time, Are Perfect Squares*, INTEGERS,
volume 26, paper A35.  The PDF is
https://math.colgate.edu/~integers/aa35/aa35.pdf.

The paper considers `a + b + c`, `a*b + b*c + c*a`, and `a*b*c`.  Lemma 1 is
about rational sums of two rational squares.  Lemma 2 sends `(a,b,c)` to
`(a*b,b*c,c*a)`.  Lemma 3 includes the rescaling of a rational solution to an
integer solution whose entries are sums of two integer squares.

Theorem 1 has four two-parameter families.  Theorem 2 has four families in
which all three entries are themselves squares.  Theorem 3 has one family in
which all three entries are sums of two **nonzero** integer squares.

The parameter values in Theorems 1 and 2 are arbitrary integers, matching
the source; `IsSquare` includes the value `0`.  Theorem 3 is stated in the
nondegenerate range used in its proof.  The printed words "arbitrary integer
parameters" cannot be read literally for the stronger nonzero-square
conclusion: at `(r,s) = (0,1)`, family (3.34) gives entries `0`, `1`, and
`0`.  We therefore assume `r ≠ 0` and `s ≠ 0`.  The degree-eight factor
that occurs as a denominator in Equation (3.38) is then automatically
nonzero: if it vanished, `x = (r / s)^2` would be a positive rational
root of the monic polynomial `x^4 + 2*x^3 - 12*x^2 - 6*x - 1`; the
rational-root theorem leaves only `x = 1`, where the value is `-16`.
For nonzero `r` and `s`, the degree-six and degree-twelve factors below
are positive because every displayed monomial term is positive.

The ambiguous exponent in Family (3.30), where the third entry is
`64*m^4*n^4*(m^2 - n^2)^4`, was pinned against the tabulated example
`(m,n) = (1,2)`, which gives `11025`, `19600`, and `82944`.  With exponent
`2` instead of `4`, the displayed `82944` would be wrong.
-/
module

public import MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresFamily334

public import MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresFamily333

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Group.Even
public import MathlibExt.NumberTheory.ThreeIntegersSymmetricSquares
public import MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresFamily330
public import MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresFamily331
public import MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresFamily332
public import MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresHasSquareElementarySymmetricFunctionsFamily34
public import MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresHasSquareElementarySymmetricFunctionsFamily35
public import MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresFamily36

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresWanted


private abbrev firstShiftedSextic (s t : ℤ) : ℤ :=
  s ^ 6 - s ^ 4 * t ^ 2 - 5 * s ^ 2 * t ^ 4 + t ^ 6

private abbrev secondShiftedSextic (s t : ℤ) : ℤ :=
  3 * s ^ 6 + s ^ 4 * t ^ 2 + s ^ 2 * t ^ 4 - t ^ 6

private abbrev shiftedQuartic (m n : ℤ) : ℤ :=
  m ^ 4 - 6 * m ^ 2 * n ^ 2 + n ^ 4

private abbrev firstDegreeTwelve (m n : ℤ) : ℤ :=
  m ^ 12 - 26 * m ^ 10 * n ^ 2 + 79 * m ^ 8 * n ^ 4
    - 44 * m ^ 6 * n ^ 6 + 79 * m ^ 4 * n ^ 8
    - 26 * m ^ 2 * n ^ 10 + n ^ 12

private abbrev secondDegreeTwelve (m n : ℤ) : ℤ :=
  m ^ 12 - 10 * m ^ 10 * n ^ 2 + 15 * m ^ 8 * n ^ 4
    - 204 * m ^ 6 * n ^ 6 + 15 * m ^ 4 * n ^ 8
    - 10 * m ^ 2 * n ^ 10 + n ^ 12

private abbrev degreeEightFactor (r s : ℤ) : ℤ :=
  r ^ 8 + 2 * r ^ 6 * s ^ 2 - 12 * r ^ 4 * s ^ 4
    - 6 * r ^ 2 * s ^ 6 - s ^ 8

private abbrev degreeTwelveFactor (r s : ℤ) : ℤ :=
  r ^ 12 + 6 * r ^ 10 * s ^ 2 + 87 * r ^ 8 * s ^ 4
    + 108 * r ^ 6 * s ^ 6 + 55 * r ^ 4 * s ^ 8
    + 14 * r ^ 2 * s ^ 10 + s ^ 12

private abbrev degreeSixFactor (r s : ℤ) : ℤ :=
  5 * r ^ 6 + 3 * r ^ 4 * s ^ 2 + 3 * r ^ 2 * s ^ 4 + s ^ 6

end MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresWanted
