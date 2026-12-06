# Gaudin–Mehta sine-kernel limit of the GUE kernel at the origin

Near the center of the spectrum, the GUE Hermite kernel, rescaled by the mean eigenvalue spacing, converges to the Dyson sine kernel $\frac{\sin(\pi(u - v))}{\pi(u - v)}$.

Let $K_N$ be the Hermite kernel of the eigenvalue point process of an $N \times N$ normalized GUE matrix, and let $\rho_{\mathrm{sc}}(0) = \frac{1}{\pi}$ be the semicircle density at $0$. Then uniformly on compact subsets of $\mathbb{R}^2$,

$$
\lim_{N \to \infty} \frac{1}{N \rho_{\mathrm{sc}}(0)} K_N\left(\frac{u}{N \rho_{\mathrm{sc}}(0)},\; \frac{v}{N \rho_{\mathrm{sc}}(0)}\right) = K_{\mathrm{sine}}(u, v) := \frac{\sin(\pi(u - v))}{\pi(u - v)},
$$

with $K_{\mathrm{sine}}(u, u) = 1$, so the locally rescaled eigenvalues near $0$ converge weakly to the sine determinantal point process.

## Depends on

- [Semicircle distribution defined by its density](../../high-dimensional-probability/wigner-s-semicircle-law/semicircle-real.md)
- [Determinantal structure of GUE eigenvalues with the Hermite kernel](gue-hermite-kernel-and-gaudin-mehta-sine-limit.md)

## Proof depends on

- [Semicircle distribution defined by its density](../../high-dimensional-probability/wigner-s-semicircle-law/semicircle-real.md)
- [Determinantal structure of GUE eigenvalues with the Hermite kernel](gue-hermite-kernel-and-gaudin-mehta-sine-limit.md)
- [Fredholm determinant formula for gap probabilities of determinantal point processes](fredholm-determinant-gap-probability.md)

## Expansion

The analogous limit at other bulk energies $E \in (-2, 2)$, rescaled by $N \rho_{\mathrm{sc}}(E)$, is Anderson–Guionnet–Zeitouni, Exercise 3.7.5.

## Sources

- G. W. Anderson, A. Guionnet, and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge Studies in Advanced Mathematics 118, Cambridge University Press (2010), [Cambridge University Press](https://doi.org/10.1017/CBO9780511801334), Chapter 3, Section 3.1, Theorem 3.1.1, and Section 3.5, Lemma 3.5.1.
