# Polynomial Fourier symbols of differential operators on tempered distributions

Let $T$ be a tempered distribution on $\mathbb R^n$ and let $P=\sum_{|\alpha|\le d} c_\alpha\partial^\alpha$ have constant complex coefficients. In the symmetric angular convention the Fourier transform of $PT$ satisfies

$$
\widehat{PT}=p\,\widehat T,\qquad p(k)=\sum_{|\alpha|\le d}c_\alpha(ik)^\alpha.
$$

The distribution derivative acts on tests by $\langle\partial^\alpha T,\varphi\rangle=(-1)^{|\alpha|}\langle T,\partial^\alpha\varphi\rangle$. Multiplication by $p$ means testing against $p\varphi$.

## Depends on

- [Tempered distribution](../tempered-distributions/definitions-and-examples/tempered-distribution.md)
- [Angular Fourier transforms on tempered distributions](angular-fourier-transforms-on-tempered-distributions.md)
- [Multi-index monomial](../../harmonic-analysis/integral-transforms/hausdorff-moment-problem/monomial-2.md)
- [Mixed Partial](../spaces-of-test-functions/mixed-partial.md)

## Proof depends on

- [The complex exponential is holomorphic and equal to its own derivative](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/complex-exponential-derivative.md): each derivative in $k$ of the Fourier kernel produces the corresponding coordinate factor in $x$.
- [Parameter derivative of an integral under a dominated derivative](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): apply differentiation under the test integral to each Schwartz test; its polynomial multiples are integrable. Transposition transfers this test identity to the distributional derivative, and linearity combines the terms of $P$.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 11](https://www.math.ucdavis.edu/~hunter/book/ch11.pdf#page=28), §11.9, Example 11.39, p. 314 (the operator and its full symbol); §11.3, Definition 11.10, (11.8), p. 295; §§11.5–11.6, Proposition 11.25, (11.19)–(11.20), pp. 301–302, and the displayed distribution derivative rule on p. 307.
