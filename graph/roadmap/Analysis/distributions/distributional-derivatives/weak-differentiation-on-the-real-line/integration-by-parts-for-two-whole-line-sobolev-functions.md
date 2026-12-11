# Integration by parts for two whole-line Sobolev functions

Let $f$ and $h$ belong to $H^1(\mathbb R;\mathbb C)$, so that both functions and their first weak derivatives $Df$ and $Dh$ lie in $L^2(\mathbb R;\mathbb C)$. Then the two integrals over the whole real line satisfy

$$
\int_{\mathbb R} f(x)\,Dh(x)\,dx
   =-\int_{\mathbb R} Df(x)\,h(x)\,dx.
$$

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): applied to real and imaginary parts for complex functions.
- [Sobolev space $W^{k,p}(\mathbb{R}^n)$](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): take $n=1$ and $p=2$, componentwise for complex functions.
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Whole-line mollification in the Sobolev norm](whole-line-mollification-in-the-sobolev-norm.md): compactly supported smooth approximation of both factors for $k=1$.
- [Integration by parts on `ℝⁿ`](../../../../Probability/stochastic-calculus/fokker-planck-equation/integral-mul-pderiv-eq-neg.md): use the one-dimensional identity on the real and imaginary parts of the smooth approximants; their compact support removes the boundary terms.
- [Continuous right Inner](../../../not-yet-classified/right/continuous-right-inner.md): specialize joint continuity to the scalar Hilbert space $L^2(\mathbb R;\mathbb C)$, and conjugate the first factor to obtain continuity of the bilinear product integral.

## Sources

- J. K. Hunter and B. Nachtergaele, [*Applied Analysis*, ch. 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=20), World Scientific, 2001, §10.4, Proposition 10.20, (10.31), and its proof, pp. 263–264; Definition 10.17, p. 262, for the weak derivatives.
