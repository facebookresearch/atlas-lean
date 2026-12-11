# Every derivative of the standard Gaussian has a Hermite polynomial factor

Set $g(x)=\exp(-x^2/2)$ for $x\in\mathbb R$. For all natural numbers $n$ and real $x$,

$$g^{(n)}(x)=(-1)^n\,\mathrm{He}_n(x)\,g(x),$$

where $\mathrm{He}_n(x)$ is the value of the integer-coefficient probabilists’ Hermite polynomial at $x$. The derivative of order zero means $g$ itself.

## Remarks

- [The probabilists’ Hermite polynomials](probabilists-hermite.md)
- [Derivative of the Gaussian](../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/has-deriv-at-gaussian.md)
- [Hermite expansion and information exponent of a link function](../../../ComputerScience/machine-learning/neural-networks/feature-learning-single-and-multi-index/hermite-expansion-and-information-exponent.md)

## Sources

- Keith Y. Patarroyo, [*A digression on Hermite polynomials*](https://arxiv.org/pdf/1901.01648v1), arXiv:1901.01648v1 (7 January 2019), §2.2, p. 8, (10), for the Rodrigues formula with the weight $\exp(-x^2/2)$, rearranged to give the derivative.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.deriv_gaussian_eq_hermite_mul_gaussian](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Hermite/Gaussian.lean#L37 "Polynomial.deriv_gaussian_eq_hermite_mul_gaussian").
