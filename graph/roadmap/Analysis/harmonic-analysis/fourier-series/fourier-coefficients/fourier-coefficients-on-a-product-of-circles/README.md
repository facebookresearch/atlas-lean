# Fourier coefficients on a product of circles

Let $D$ be finite, let $T=(\mathbb R/\mathbb Z)^D$, and let $f:T\to E$ take values in a complex normed space. For $n\in\mathbb Z^D$ its Fourier coefficient is the integral of $e^{-2\pi i\sum_{j\in D}n_jt_j}f(t)$ against normalised volume on $T$, using the Bochner integral convention. Here $t_j$ may be represented by any real lift of its class modulo $1$: the integer frequencies make the phase independent of the lifts. The exponential acts by complex scalar multiplication. The Bochner integral is zero for a nonintegrable integrand or incomplete target.

## Idea

A frequency can wind twice around one coordinate and backwards around another. Its integer coordinates make the phase independent of the representatives chosen for the circle coordinates.

## Statements

- [Integration against a torus character](integration-against-a-torus-character.md) (`UnitAddTorus.mFourierCoeff`)
