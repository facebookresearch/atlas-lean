/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.NumberTheory.Height.LehmerConstant

@[expose] public section

namespace MathlibExt.NumberTheory.LehmerConstant

open Polynomial

/-!
# Catalogue bound and open conjecture for Lehmer's Mahler measure constant

For Lehmer's constant `L`, the provider proves the elementary bounds `1 ≤ L ≤ 2`
and the sharper upper bound `L ≤ 1176281/1000000` witnessed by Lehmer's polynomial.
This file records Smyth's theorem for nonreciprocal polynomials and Lehmer's open
conjecture `1 < L` as `theorem_wanted` targets; neither is proved or assumed here.
-/

/-- **Smyth's theorem for nonreciprocal polynomials.** Let $f \in \mathbb{Z}[X]$ be an integer
polynomial that is not reciprocal and whose constant term $f(0)$ is nonzero. Then the Mahler
measure of $f$ is at least the Mahler measure of Smyth's polynomial $X^3 - X - 1$.

Source: Smyth (1971), as quoted in the catalogue: a nonreciprocal
integer polynomial with nonzero constant term has Mahler measure at
least that of `X^3 - X - 1` (the plastic number `1.324717...`). -/
theorem_wanted smyth1971Nonreciprocal_wanted (f : Polynomial ℤ)
    (hf : ¬ IsReciprocal f) (hf0 : Polynomial.eval 0 f ≠ 0) :
    intMahlerMeasure smythPolynomial ≤ intMahlerMeasure f

/-- **Lehmer's conjecture for Mahler measure.** Let
$L = \inf \{ M(f) : f \in \mathbb{Z}[X],\ 1 < M(f) \}$ be Lehmer's constant, where $M(f)$ is the
Mahler measure of an integer polynomial $f$. Then $1 < L$, meaning that Mahler measures strictly
larger than $1$ among integer polynomials do not accumulate at $1$.

Since $1 \le L$ and $L = 1 \iff \text{LehmerQuestion}$ are proved in
`MathlibExt.NumberTheory.Height.LehmerConstant`, this statement is equivalent to the negative
answer to Lehmer's 1933 question (`¬ LehmerQuestion`). As recorded in *Optimization Constants in
Mathematics* (constant 40a, commit `e43a740f04d2439fee8818e1def909ad3f679ae9`, 13 December 2026)
and Borwein, Dobrowolski and Mossinghoff (2007), the best known lower bound is $1$ and whether
$1 < L$ holds remains open; this `theorem_wanted` target neither proves nor assumes it.

Source: D. H. Lehmer, *Factorization of Certain Cyclotomic Functions*, Annals of Mathematics
**34**(3) (1933), 461–479, https://doi.org/10.2307/1968172; P. Borwein, E. Dobrowolski and
M. J. Mossinghoff, *Lehmer's problem for polynomials with odd coefficients*, Annals of Mathematics
**166**(2) (2007), 347–366, https://doi.org/10.4007/annals.2007.166.347; D. Davis, P. Ivanisvili,
T. Tao and contributors, *Optimization Constants in Mathematics*, constant 40a at commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/40a.md. -/
public theorem_wanted lehmerConjecture : 1 < lehmerConstant

end MathlibExt.NumberTheory.LehmerConstant
