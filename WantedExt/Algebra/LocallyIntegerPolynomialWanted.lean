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


/-- **Prime integer polynomials stay prime in LIP(U).** Let $U \subseteq \mathbb{Z}$ be infinite
and let $p$ be a prime element of $\mathbb{Z}[x]$ (a prime of $\mathbb{Z}$, or an irreducible
integer polynomial of content $1$). Then the function $u \mapsto p(u)$, the image of $p$ under
the evaluation map $\mathbb{Z}[x] \to \mathrm{LIP}(U)$, is a prime element of $\mathrm{LIP}(U)$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Corollary 2 (`integers-2025-A41-cor-2`). -/
public theorem_wanted prime_polynomialToLIP {U : Set ℤ} (hU : U.Infinite) {p : ℤ[X]}
    (hp : Prime p) : Prime (polynomialToLIP U p)

/-- **Locally integer polynomial functions on density one sets of positive integers.** Say that
a set $S$ of positive integers has natural density one if $\#(S \cap [1, x]) / x \to 1$ as the
natural number $x$ tends to infinity, and write $\mathrm{LIP}(S)$ for the ring of locally
integer polynomial (LIP) functions $S \to \mathbb{Z}$. Let $U$ be a set of positive integers of
natural density one and let $f : \mathbb{Z} \to \mathbb{Z}$. Then the restriction of $f$ to $U$
lies in $\mathrm{LIP}(U)$ if and only if every $a \in U$ lies in some $W \subseteq U$ of natural
density one such that the restriction of $f$ to $W$ lies in $\mathrm{LIP}(W)$.

In the density one topology on the positive integers the nonempty open sets are the sets of
natural density one, so this says that a function which is LIP on an open neighbourhood of each
point of a nonempty open set $U$ is LIP on $U$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Corollary 4 (`integers-2025-A41-cor-4`). -/
public theorem_wanted lip_sheaf_densityOne_nat (U : Set ℤ) (hUS : U ⊆ {n | 0 < n})
    (hU : Tendsto (fun x : ℕ => ((U ∩ Set.Icc 1 (x : ℤ)).ncard : ℝ) / x) atTop (𝓝 1))
    (f : ℤ → ℤ) :
    (∀ a ∈ U, ∃ W ⊆ U, a ∈ W ∧
      Tendsto (fun x : ℕ => ((W ∩ Set.Icc 1 (x : ℤ)).ncard : ℝ) / x) atTop (𝓝 1) ∧
      W.domRestrict f ∈ lipSubring W) ↔ U.domRestrict f ∈ lipSubring U

/-- **Locally integer polynomial functions on cofinite sets of primes.** Let $P$ be the set of
positive prime numbers in $\mathbb{Z}$, let $U \subseteq P$ with $P \setminus U$ finite, let
$f : \mathbb{Z} \to \mathbb{Z}$, and for $S \subseteq \mathbb{Z}$ write $\mathrm{LIP}(S)$ for the
ring of locally integer polynomial (LIP) functions $S \to \mathbb{Z}$. Then the restriction of
$f$ to $U$ lies in $\mathrm{LIP}(U)$ if and only if every $a \in U$ lies in some $W \subseteq U$
with $P \setminus W$ finite such that the restriction of $f$ to $W$ lies in $\mathrm{LIP}(W)$.

In the cofinite topology on $P$ the nonempty open sets are the subsets with finite complement,
so this says that a function which is LIP on an open neighbourhood of each point of a nonempty
open set $U$ is LIP on $U$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Corollary 5 (`integers-2025-A41-cor-5`). -/
public theorem_wanted lip_sheaf_cofinite_primes (U : Set ℤ) (hUS : U ⊆ {p | Prime p ∧ 0 < p})
    (hU : ({p : ℤ | Prime p ∧ 0 < p} \ U).Finite) (f : ℤ → ℤ) :
    (∀ a ∈ U, ∃ W ⊆ U, a ∈ W ∧ ({p : ℤ | Prime p ∧ 0 < p} \ W).Finite ∧
      W.domRestrict f ∈ lipSubring W) ↔ U.domRestrict f ∈ lipSubring U


end

end MetaMathlibExt
