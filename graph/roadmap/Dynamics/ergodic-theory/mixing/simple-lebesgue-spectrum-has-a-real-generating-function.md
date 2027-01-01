# A simple Lebesgue spectrum has a real generating function

Let $T$ be a measurable map that preserves a probability $\mu$ on $X$ and has a measurable inverse modulo null sets. Let $H_0=\{g\in L^2(\mu;\mathbb C):\int g\,d\mu=0\}$ and $Ug=g\circ T$ for $g\in H_0$. The circle $\mathbb R/\mathbb Z$ carries its Haar probability. The following three conditions are equivalent.

1. There is an $f\in H_0$ that is real almost everywhere, such that the functions $U^nf$, $n\in\mathbb Z$, are orthonormal and their complex linear span is dense in $H_0$.
2. There is an $f\in H_0$ with these properties, but possibly not real.
3. There is a surjective complex linear isometry $W:H_0\to L^2(\mathbb R/\mathbb Z;\mathbb C)$ such that, for every $g\in H_0$, $(W(Ug))(z)=e^{2\pi iz}(Wg)(z)$ for almost every $z$.

If they hold, $T$ is [strongly mixing](is-mixing.md). In particular, $T$ is ergodic.

## Depends on

- [Strong mixing](is-mixing.md)
- [Normalized Haar measure on the additive circle](../../../Analysis/harmonic-analysis/fourier-series/fourier-basis-of-the-circle/normalized-haar.md)

## Proof depends on

- [Fourier Hilbert basis on a circle](../../../Analysis/harmonic-analysis/fourier-series/fourier-basis-of-the-circle/basis.md)
- [Vanishing Fourier coefficients detect the zero integrable function](../../../Analysis/harmonic-analysis/fourier-series/fourier-coefficients/integrable-uniqueness/ae-eq-zero-of-integrable-of-fourier-coef.md)
- [Riemann–Lebesgue lemma on the circle](../../../Analysis/harmonic-analysis/fourier-series/fourier-coefficients/riemann-lebesgue-lemma/tendsto-fourier-coeff-cofinite.md)
- [Mixing implies ergodicity](ergodic.md)

## Expansion

First look in the literature on the spectral theory of dynamical systems for the place of the statement on real functions. A good expansion separates three steps: conditions 2 and 3 describe the same isometry; complex conjugation on $H_0$ becomes the map $\varphi\mapsto\psi(z)\,\overline{\varphi(-z)}$ on the circle, with an even function $\psi$ of modulus one; and the correlations are Fourier coefficients of integrable functions.

## Related topics

- [Circle measures for Koopman correlations](circle-measures-for-koopman-correlations.md): condition 2 says that the measure of $f$ is the Haar probability and that the orbit of $f$ spans $H_0$.

## Sources

- That conditions 2 and 3 are equivalent and give mixing is well known; the statement on real functions and the proof given with this page are derived here.
