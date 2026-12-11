# A smooth graph criterion for a weak derivative

Fix $f,g\in L^2(\mathbb R;\mathbb C)$. The following two conditions on this pair are equivalent:

1. For every smooth compactly supported $\varphi:\mathbb R\to\mathbb C$,

    $$
    \int_{\mathbb R}g(x)\varphi(x)\,dx=-\int_{\mathbb R}f(x)\varphi'(x)\,dx.
    $$

2. There exist smooth functions $w_n:\mathbb R\to\mathbb C$ with $w_n,w'_n\in L^2(\mathbb R)$ such that

    $$
    \lim_{n\to\infty}\|w_n-f\|_2=0,\qquad
    \lim_{n\to\infty}\|w'_n-g\|_2=0.
    $$

Here the first condition says that $g$ is the weak derivative of $f$; the primes on the smooth functions denote classical derivatives.

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): applied to real and imaginary parts for complex functions.
- [Test function on an open set](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): applied to real and imaginary parts for complex tests.
- [Partial derivative](../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md): ordinary differentiation in the single real variable, componentwise.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Whole-line mollification in the Sobolev norm](whole-line-mollification-in-the-sobolev-norm.md)

## Expansion

Attach the closedness of whole-line weak differentiation and its agreement with classical differentiation for smooth functions with square-integrable derivative (§10.4, (10.29)–(10.30) and Proposition 10.18, pp. 261–262).

## Sources

- J. K. Hunter and B. Nachtergaele, [*Applied Analysis*, ch. 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=19), World Scientific, 2001, §10.4, (10.29)–(10.30), pp. 261–262; Definition 10.17, Proposition 10.18 and the smooth-sequence characterization immediately before Theorem 10.19, pp. 262–263.
