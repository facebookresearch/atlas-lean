# Convolution of finite measures on the circle

Let $\mu$ and $\nu$ be finite positive Borel measures on $\mathbb T=\mathbb R/2\pi\mathbb Z$. Their *convolution* $\mu*\nu$ is the image of the product measure $\mu\otimes\nu$ under the addition $\mathbb T\times\mathbb T\to\mathbb T$, $(x,y)\mapsto x+y$. So $\mu*\nu$ is a finite positive Borel measure, and

$$
\int_{\mathbb T}\varphi\,d(\mu*\nu)=\int_{\mathbb T}\int_{\mathbb T}\varphi(x+y)\,d\nu(y)\,d\mu(x)
$$

for every bounded Borel function $\varphi:\mathbb T\to\mathbb C$. The [Fourier coefficients](fourier-coeff-measure.md) satisfy

$$
\widehat{(\mu*\nu)}_k=\hat\mu_k\,\hat\nu_k\qquad\text{for all }k\in\mathbb Z .
$$

In particular the total mass of $\mu*\nu$ is the product of the total masses. The convolution is commutative and associative, and the point mass $\delta_0$ is its neutral element.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../convolutions-and-translates-on-the-circle/t.md)
- [Fourier coefficients of a measure on the circle](fourier-coeff-measure.md)
- [Transporting a measure along a function](../../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md), for the image measure

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- The integral against an image measure: $\int g\,d(f_*\mu)=\int g\circ f\,d\mu$ (Mathlib, `MeasureTheory.integral_map`)
- [Fourier coefficients determine a finite measure on the circle](fourier-coefficients-determine-a-measure-on-the-circle.md), for commutativity, associativity and the neutral element

## Expansion

In Mathlib the convolution of measures on an additive monoid is `MeasureTheory.Measure.conv`. Look for the product rule in a textbook on harmonic analysis and cite it with an exact locator.

## Sources

- Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge University Press, 2004, Chapter I, for the convolution of measures on the circle, as background.

The proofs are derived here.
