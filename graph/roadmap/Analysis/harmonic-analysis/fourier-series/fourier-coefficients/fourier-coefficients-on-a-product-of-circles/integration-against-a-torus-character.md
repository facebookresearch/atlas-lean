# Integration against a torus character

Let $D$ be finite, let $T=(\mathbb R/\mathbb Z)^D$, and let $f:T\to E$ take values in a complex normed space. For $n\in\mathbb Z^D$ its Fourier coefficient is the integral of $e^{-2\pi i\sum_{j\in D}n_jt_j}f(t)$ against normalised volume on $T$, using the Bochner integral convention. Here $t_j$ may be represented by any real lift of its class modulo $1$: the integer frequencies make the phase independent of the lifts. The exponential acts by complex scalar multiplication. The Bochner integral is zero for a nonintegrable integrand or incomplete target.

Source: Mathlib, [`UnitAddTorus.mFourierCoeff`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Fourier/AddCircleMulti.lean#L251 "UnitAddTorus.mFourierCoeff").
