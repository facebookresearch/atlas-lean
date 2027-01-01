# Fourier coefficients determine a finite measure on the circle

Let $\mathbb T=\mathbb R/2\pi\mathbb Z$, and let $\mu$ and $\nu$ be finite complex Borel measures on $\mathbb T$ with

$$
\int_{\mathbb T}e^{ikx}\,d\mu(x)=\int_{\mathbb T}e^{ikx}\,d\nu(x)\qquad\text{for all }k\in\mathbb Z .
$$

Then $\mu=\nu$.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../convolutions-and-translates-on-the-circle/t.md)
- [Fourier coefficients of a measure on the circle](fourier-coeff-measure.md), here also for complex measures

## Proof depends on

- [Stone–Weierstrass theorem for star subalgebras](../../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md), for the density of the trigonometric polynomials in the continuous functions
- [Finite measures are determined by integrals of bounded continuous functions](../../../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md)
- The Jordan decomposition of a finite signed measure into two finite positive measures (Mathlib, `MeasureTheory.SignedMeasure.toJordanDecomposition`)

## Expansion

Look for the statement in a textbook on harmonic analysis and cite it with an exact locator.

## Sources

- Y. Katznelson, *An Introduction to Harmonic Analysis*, 3rd ed., Cambridge University Press, 2004, Chapter I, for Fourier–Stieltjes coefficients, as background.

The proof is derived here.
