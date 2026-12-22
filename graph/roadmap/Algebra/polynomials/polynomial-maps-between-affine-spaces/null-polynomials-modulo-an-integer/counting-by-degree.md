# Counting polynomial functions using the factorial degrees

Fix an integer $n\geq2$ and write $R=\mathbb Z/n\mathbb Z$. Let $\Psi(n)=|G(R)|$, let $\beta_1>\cdots>\beta_t$ be the factorial degree sequence, and set $g_i=\gcd(n,\beta_i!)$. Then

$$\Psi(n)=\frac{n^{\beta_1}}{\displaystyle\prod_{i=2}^{t}g_i^{\beta_{i-1}-\beta_i}}.$$

The numerator counts polynomials with no terms of degree $\beta_1$ or higher. The denominator counts the null polynomials subject to that same bound; it equals $1$ if $t=1$. This counts distinct induced functions, not distinct formal polynomials.

## Depends on

- [Polynomial functions and null polynomials on a residue ring](polynomial-functions.md)
- [The factorial degrees descend from the factorial threshold to the least prime divisor](factorial-degrees.md)
- [Unique expansion of a null polynomial in the basic null polynomials](unique-expansion.md)

## Proof depends on

- [Unique expansion of a null polynomial in the basic null polynomials](unique-expansion.md)
- [Least degree of a monic null polynomial](factorial-threshold.md)
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../../../GroupTheory/group-basics/lagrange-theorem.md)
- [Number of functions agreeing with a given one on a set](../../../../Combinatorics/elementary-enumeration/functions-with-prescribed-values/card-filter-univ-eq-on.md)

## Expansion

The quotient count needs reduction by the monic null polynomial and the sizes of the fibers of evaluation. For each bounded multiplier, count coefficient choices as functions on its allowed exponent positions.

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, §2.3, Corollary 9 and proof, p. 10, in quotient form using $g_1=n$ and $g_i=n/\alpha_i$.
