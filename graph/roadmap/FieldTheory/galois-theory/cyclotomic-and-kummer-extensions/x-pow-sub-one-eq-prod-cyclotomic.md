# $X^n - 1$ is the product of the cyclotomic polynomials $\Phi_d$ over the divisors $d$ of $n$

For every integer $n \ge 1$,

$$X^n - 1 = \prod_{d \mid n} \Phi_d(X)$$

in $\mathbb{C}[X]$, where $d$ runs over the positive divisors of $n$ and $\Phi_d$ is the
[$d$-th cyclotomic polynomial](cyclotomic-polynomial.md).

Mathlib states this for its $n$-th cyclotomic polynomial over every commutative ring; over $\mathbb{C}$ that polynomial is the polynomial $\Phi_n$ of this page ([`Polynomial.int_cyclotomic_spec`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean#L244 "Polynomial.int_cyclotomic_spec"), [`Polynomial.map_cyclotomic_int`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean#L238 "Polynomial.map_cyclotomic_int")).

## Sources

- J. S. Milne, *Fields and Galois Theory*, version 5.10 (2022), <https://www.jmilne.org/math/CourseNotes/FT.pdf>,
  Chapter 5, section "Cyclotomic extensions", p. 65: the identity $X^n - 1 = \prod_{d \mid n} \Phi_d(X)$, with the
  reason that each $n$-th root of $1$ is a primitive $d$-th root of $1$ for exactly one positive divisor $d$ of $n$.
- Keith Conrad, *Cyclotomic extensions*, expository notes, PDF of 12 November 2025,
  <https://kconrad.math.uconn.edu/blurbs/galoistheory/cyclotomic.pdf>, §5, p. 9, identity (1).
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Polynomial.prod_cyclotomic_eq_X_pow_sub_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean#L335 "Polynomial.prod_cyclotomic_eq_X_pow_sub_one").
