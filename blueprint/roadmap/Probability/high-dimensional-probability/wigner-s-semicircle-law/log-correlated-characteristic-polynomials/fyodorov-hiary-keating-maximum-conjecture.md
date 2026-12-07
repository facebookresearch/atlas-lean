# Fyodorov–Hiary–Keating maximum conjecture for characteristic polynomials

The **Fyodorov–Hiary–Keating (FHK) conjecture** predicts that the centered maximum of $\log|\det(I - e^{-i\theta} U_N)|$ for CUE (and of $\log|\det(H_N - E I)|$ on a bulk interval for Wigner matrices) behaves as $\sqrt{2/\beta}\bigl(\log N - \frac{3}{4}\log\log N\bigr) + Z_N$, with $Z_N$ converging to a randomly shifted Gumbel law.

Originally formulated by Fyodorov, Hiary, and Keating (2012) to link random matrix characteristic polynomials, freezing transitions of log-correlated fields, and extreme values of the Riemann zeta function, the **Fyodorov–Hiary–Keating (FHK) maximum prediction** states:

1. **Circular unitary ensemble (CUE, $\beta = 2$):** For Haar-distributed $U_N \in U(N)$, setting

    $$
    M_N^{\mathrm{CUE}} := \max_{\theta \in [0, 2\pi]} \log\bigl|\det(I - e^{-i\theta} U_N)\bigr|,
    $$

    the centered maximum $M_N^{\mathrm{CUE}} - \log N + \frac{3}{4}\log\log N$ converges in distribution as $N \to \infty$ to a nondegenerate random variable $X_\infty$ (convergence in distribution is established by Paquette–Zeitouni 2025). The exact limiting law conjectured by Fyodorov–Hiary–Keating (and identified as the sum of two independent scale-$1/2$ Gumbel random variables $\frac{1}{2}(G_1 + G_2)$ by Subag–Zeitouni 2015) has density $4 e^{-2y} K_0(2 e^{-y})$ and cumulative distribution function

    $$
    \mathbb{P}(X_\infty \le y) = 2 e^{-y} K_1(2 e^{-y}), \qquad y \in \mathbb{R},
    $$

    where $K_\nu$ is the modified Bessel function of the second kind (so $\mathbb{P}(X_\infty \le y) \to 1$ as $y \to +\infty$ with upper tail $\mathbb{P}(X_\infty > y) \sim 2 y e^{-2y}$, and $\mathbb{P}(X_\infty \le y) \to 0$ as $y \to -\infty$). The exact Bessel / sum-of-two-Gumbels identification of the limiting law remains conjectural.

2. **Hermitian Wigner and general $\beta$-ensemble extension:** For a bulk compact interval $I \subset (-2, 2)$ and an $N \times N$ Hermitian Wigner matrix ($\beta \in \{1, 2\}$) or one-cut regular $\beta$-ensemble ($\beta > 0$) with centered log-characteristic polynomial $L_N(E)$,

    $$
    \sqrt{\frac{\beta}{2}} \max_{E \in I} \bigl(\operatorname{Re} L_N(E) - \mathbb{E}[\operatorname{Re} L_N(E)]\bigr) = \log N - \frac{3}{4}\log\log N + Z_N,
    $$

    where $Z_N$ is conjectured to converge in distribution to a randomly shifted Gumbel random variable $Z_\infty$ satisfying $c y e^{-2y} \le \mathbb{P}(Z_\infty > y) \le c^{-1} y e^{-2y}$ as $y \to +\infty$ (the subleading shift $-\frac{3}{4}\log\log N$ contrasts with the $-\frac{1}{4}\log\log N$ shift of $N$ i.i.d. Gaussians of variance $\frac{1}{2}\log N$).

## Depends on

- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)
- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)

## Proof depends on

- [Logarithm of the characteristic polynomial of a random matrix](log-characteristic-polynomial-field.md)
- [Circular beta-ensemble, CMV matrices, and Prüfer phases](circular-beta-ensemble-and-prufer-phases.md)

## Sources

- Y. V. Fyodorov, G. A. Hiary, and J. P. Keating, *Freezing transition, characteristic polynomials of random matrices, and the Riemann zeta function*, Phys. Rev. Lett. 108 (2012), no. 17, 170601, [DOI](https://doi.org/10.1103/PhysRevLett.108.170601).
- E. Subag and O. Zeitouni, *Freezing and decorated Poisson point processes*, Comm. Math. Phys. 337 (2015), no. 1, 55–92, [DOI](https://doi.org/10.1007/s00220-015-2303-2), Section 1 (sum-of-two-Gumbels identification).
- Y. V. Fyodorov and N. J. Simm, *On the distribution of the maximum value of the characteristic polynomial of GUE random matrices*, Nonlinearity 29 (2016), no. 9, 2837–2855, [DOI](https://doi.org/10.1088/0951-7715/29/9/2837) (GUE conjecture).
- E. Paquette and O. Zeitouni, *The extremal landscape for the $\mathrm{C}\beta\mathrm{E}$ ensemble*, Forum Math. Sigma 13 (2025), e1, 1–126, [DOI](https://doi.org/10.1017/fms.2024.129), Section 1, Theorem 1.1 (distributional convergence for CUE and $\mathrm{C}\beta\mathrm{E}$).
- P. Bourgade, P. Lopatto, and O. Zeitouni, *Optimal rigidity and maximum of the characteristic polynomial of Wigner matrices*, Geom. Funct. Anal. 35 (2025), no. 1, 161–253, [DOI](https://doi.org/10.1007/s00039-025-00701-5), Section 1.1, Problem 1.
