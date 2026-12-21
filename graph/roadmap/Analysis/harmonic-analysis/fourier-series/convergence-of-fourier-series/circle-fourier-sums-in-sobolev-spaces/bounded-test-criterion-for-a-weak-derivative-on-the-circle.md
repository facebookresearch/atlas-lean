# Bounded test criterion for a weak derivative on the circle

Use Lebesgue measure on one period of $\mathbb T=\mathbb R/(2\pi\mathbb Z)$. For $f\in L^2(\mathbb T;\mathbb C)$ write $a_n=(2\pi)^{-1/2}\int_0^{2\pi}f(x)e^{-inx}\,dx$. The Fourier condition $\sum_{n\in\mathbb Z}n^2|a_n|^2<\infty$, defining $H^1(\mathbb T)$, is equivalent to existence of $M\ge0$ such that every $C^1$ periodic test $\varphi$ satisfies

$$\left|\int_0^{2\pi} f(x)\varphi'(x)\,dx\right|\le M\|\varphi\|_2.$$

In this case the weak derivative is the unique $g\in L^2(\mathbb T)$ such that $\int g\varphi=-\int f\varphi'$ for every such test. Its normalized Fourier coefficients are $in a_n$. The test identity is bilinear.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Unique bounded extension of a bounded linear map from a dense subspace](../../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/bounded-extension-from-a-dense-subspace.md): extends the bounded test functional from the dense periodic test subspace.
- [Parseval's identity on the circle](../parseval-identity-on-the-circle.md): the weighted square sum makes the derivative coefficients square summable. Parseval and the Fourier rule for differentiating the test function yield the integration-by-parts identity, and Cauchy–Schwarz gives the bound.
- [Coefficient identity for a $C^1$ periodic function](../../absolutely-convergent-fourier-series/fourier-coeff-on-eq-of-has-deriv-at.md): the normalized coefficients of a differentiated periodic test are obtained by multiplying by $in$; the coefficient at zero vanishes by periodicity.
- [Fourier series of a square-integrable function converge in L²](../fourier-series-converges-in-l2.md): trigonometric polynomials are dense in the $L^2$ norm, so the periodic $C^1$ test space is dense for the norm in the bound.
- [Riesz representation theorem for Hilbert spaces](../../../../hilbert-spaces/riesz-representation-hilbert.md): with the inner product linear in its second argument the extension is integration against the conjugate of its Riesz representative. Use this conjugate as $g$; evaluation on $e^{-inx}$ gives the stated coefficients, so Parseval recovers the weighted square sum.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 7](https://www.math.ucdavis.edu/~hunter/book/ch7.pdf#page=11), §7.2, (7.12), Definition 7.6 and the integration-by-parts argument, pp. 157–158; (7.13) and the bounded-functional criterion of Definition 7.7, p. 159. The extension step uses [Theorem 5.19, pp. 100–101](https://www.math.ucdavis.edu/~hunter/book/ch5.pdf#page=11); the density needed here is in the $L^2$ norm of the test bound.
