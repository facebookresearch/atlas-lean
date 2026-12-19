# Hankel determinants of polynomially modified moments

Let $K$ be a field of characteristic zero, and let $L:K[t]\to K$ be linear over $K$. For every $r\ge 0$, let $p_r(t)$ be monic of degree $r$. Assume that $L(p_rp_s)=0$ when $r\ne s$ and that $\omega_r=L(p_r^2)\ne 0$ for every $r$. Write $\mu_r=L(t^r)$.

Take integers $n,d\ge 0$ and indeterminates $x_1,\ldots,x_d$. Set $Q(t)=\prod_{\ell=1}^d(t+x_\ell)$. Extend $L$ coefficientwise: if $c_r\in K[x_1,\ldots,x_d]$, write $L(\sum_r c_rt^r)=\sum_r c_r\mu_r$. Then

$$
\frac{\det\!\left[L(t^{i+j}Q(t))\right]_{0\le i,j<n}}
     {\det\!\left[\mu_{i+j}\right]_{0\le i,j<n}}
=
(-1)^{nd}\,
\frac{\det\!\left[p_{n+i-1}(-x_j)\right]_{1\le i,j\le d}}
     {\displaystyle\prod_{1\le i<j\le d}(x_i-x_j)}.
$$

The ordinary moment determinant in the left denominator is nonzero. On the right the Vandermonde product divides the numerator as a polynomial. An empty determinant and an empty product both have value $1$.

## Depends on

- [Field](../../rings-and-fields/field.md), [The additive order of one determines the characteristic](../../rings-and-fields/integral-domains-and-fields-of-fractions/characteristic-from-the-identity.md) and [Undergraduate ring theory: a reading guide](../../../RingTheory/commutative-rings/undergraduate-ring-theory-reading-guide.md), §1, for the characteristic of $K$.
- [Linear map](../../modules/linear-map.md), for the $K$-linearity of $L$.
- [Multivariate polynomials over a commutative semiring](../../polynomials/multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md), for $K[x_1,\ldots,x_d]$.
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) and [Formally orthogonal polynomial family](is-formally-orthogonal.md), here with leading coefficient $1$ in every degree and with respect to the given functional $L$.
- [Finite Hankel matrix](../../../LinearAlgebra/special-matrices/hankel-matrices/hankel-fin.md) and [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the two moment determinants and the determinant of polynomial values.

## Proof depends on

- Krattenthaler, arXiv v5, §4, Lemma 4 and (4.2)–(4.4), pp. 11–12: the determinant formed from shifted moments gives orthogonal polynomials for a modified linear functional.
- In the same proof, p. 13, expansion along the last column gives orthogonality on the evaluation side. Uniqueness up to scaling for the same functional and comparison of leading coefficients fix the factor in (4.5).

## Expansion

Formalize Theorem 1 by the orthogonal-polynomial proof in §4, translating (4.1) back to the signs and evaluation points in (1.1).

## Related results

- [Pan's theorem on generalized factorial matrices](../../../LinearAlgebra/determinants-and-matrix-identities/generalized-factorial-matrices/pan-vandermonde.md) gives the ordinary Vandermonde determinant over $\mathbb R$ or $\mathbb C$ at step zero. Its product uses the later node minus the earlier one; (1.1) above uses $x_i-x_j$ for $i<j$.

## Sources

- The identity as stated and proved in C. Krattenthaler, [*Hankel determinants of linear combinations of moments of orthogonal polynomials, II*](https://doi.org/10.1007/s11139-021-00514-8), *Ramanujan Journal* **61** (2023), no. 2, 597–627. Locators refer to [arXiv:2101.04225v5](https://arxiv.org/pdf/2101.04225v5): p. 2, setup, Theorem 1, (1.1), empty conventions and footnote 2; p. 3, Vandermonde cancellation; §4, pp. 11–13, for the orthogonal-polynomial proof.
