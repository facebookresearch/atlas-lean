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
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): applied to real and imaginary parts for complex tests.
- [Partial derivative](../../../function-spaces/sobolev-embedding-theorem/partial-deriv.md): ordinary differentiation in the single real variable, componentwise.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Whole-line mollification in the Sobolev norm](whole-line-mollification-in-the-sobolev-norm.md): at $k=1$ it approximates the function and its prescribed weak derivative together.
- [Integration by parts on `ℝⁿ`](../../../../Probability/stochastic-calculus/fokker-planck-equation/integral-mul-pderiv-eq-neg.md): apply in dimension one, with the test function as the compactly supported factor, to the real and imaginary parts. The smooth approximants need not themselves have compact support.
- [Completeness of Sobolev spaces on open domains](../../../function-spaces/sobolev-spaces-and-variational-foundations/completeness-of-sobolev-spaces-on-domains.md): use the derivative-limit assertion for $U=\mathbb R$, $k=1$, $p=2$, componentwise, to identify $g$ as the weak derivative of $f$.

## Sources

- J. K. Hunter and B. Nachtergaele, [*Applied Analysis*, ch. 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=19), World Scientific, 2001, §10.4, (10.29)–(10.30), pp. 261–262, for the classical and test identities; Definition 10.17 and Proposition 10.18, p. 262, for the weak derivative and its closed graph; the paragraph spanning pp. 262–263 for the smooth-sequence equivalence, with Theorem 10.19, p. 263, for approximation.

## Related topics

- [Meyers–Serrin theorem (H = W)](../../../function-spaces/sobolev-spaces-and-variational-foundations/meyers-serrin-density-theorem.md): the general completion interpretation of smooth Sobolev approximation.
