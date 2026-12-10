/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Ideal.Span
public import MathlibExt.Algebra.Polynomial.FactorialEvalBound
public import MathlibExt.Algebra.Polynomial.InterpolationPolyExchange
public import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomial
public import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomialComp
public import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomialInjective
public import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomialPrincipalIdeals
public import MathlibExt.Algebra.Polynomial.LocallyIntegerPolynomialRestriction
public import MathlibExt.Algebra.Polynomial.LowDegreeInterpolant
public import MathlibExt.Data.Nat.ProgressionIntersection
public import MathlibExt.Algebra.LocallyIntegerPolynomialCircuitCoeffDen
public import MathlibExt.Algebra.LocallyIntegerPolynomialDensityOne
public import MathlibExt.Algebra.LocallyIntegerPolynomialLipIUnionIff
public import MathlibExt.Algebra.LocallyIntegerPolynomialLipSheafCofiniteNat
public import MathlibExt.Algebra.LocallyIntegerPolynomialLipContinuationTwoPoints
public import MathlibExt.Algebra.LocallyIntegerPolynomialLipSheafDensityOneNat
public import MathlibExt.Algebra.LocallyIntegerPolynomialLipSheafCofinitePrimes

/-!
# Locally integer polynomial functions

Statements from Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41 (arXiv `2401.17955`, TeX source read).

For `U ⊆ ℤ`, a function `f : U → ℤ` is *locally integer polynomial* (LIP) when its restriction
to every finite subset of `U` is given by a polynomial with integer coefficients. These functions
form the ring `LIP(U)`, here `lipSubring U`; `LIP(ℤ) = Lℤ[x]` is `lipSubring Set.univ`. A function
`g : ℤ → ℤ` is LIP on `U` when `U.domRestrict g ∈ lipSubring U`. The paper's interpolation
polynomial
`f_X ∈ ℚ[x]` (the unique polynomial of degree `< |X|` agreeing with `f` on the finite set `X`) is
`interpolationPoly X f`, built from Mathlib's `Lagrange.interpolate`; "`f_X ∈ ℤ[x]`" is
`interpolationPoly X f ∈ Polynomial.lifts (Int.castRingHom ℚ)`. The paper's `ℕ` is the positive
integers.
-/

open Polynomial Filter Topology

namespace MetaMathlibExt

@[expose] public section


/-- **Prime integer polynomials stay irreducible in LIP(U).** Let $U \subseteq \mathbb{Z}$ be
infinite and let $p$ be a prime element of $\mathbb{Z}[x]$ (a prime of $\mathbb{Z}$, or an
irreducible integer polynomial of content $1$). Then the function $u \mapsto p(u)$, the image of
$p$ under the evaluation map $\mathbb{Z}[x] \to \mathrm{LIP}(U)$, is an irreducible element of
$\mathrm{LIP}(U)$. It need not be prime: for $U = \mathbb{Z}$ and $p = 2$, the quotient
$\mathrm{LIP}(\mathbb{Z}) / 2$ is not a domain.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Corollary 2 (`integers-2025-A41-cor-2`), whose proof shows irreducibility. -/
public theorem_wanted irreducible_polynomialToLIP {U : Set ℤ} (hU : U.Infinite) {p : ℤ[X]}
    (hp : Prime p) : Irreducible (polynomialToLIP U p)


end

end MetaMathlibExt
