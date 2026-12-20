# Infinite-sample approximation error floor of random-features regression

Taking the sample ratio $\psi_2 = n/d \to \infty$ at fixed feature ratio $\psi_1 = N/d$ and $\lambda > 0$ drives the variance component to zero and yields Mei–Montanari's closed-form asymptotic approximation error $F_1^2 B_{\mathrm{lsamp}}(\zeta, \psi_1, \lambda / \mu_*^2) + F_*^2$.

Under the assumptions of Mei–Montanari Theorem 2 with fixed feature ratio $\psi_1 \in (0, \infty)$, $\zeta = \mu_1 / \mu_* > 0$, and $\lambda > 0$ (setting $\bar{\lambda} = \lambda / \mu_*^2$), define (Mei–Montanari Section 5.2.3, Theorem 5, Equations (42)–(44))

$$
\omega = -\frac{\sqrt{(\psi_1 \zeta^2 - \zeta^2 - \bar{\lambda} \psi_1 - 1)^2 + 4 \psi_1 \zeta^2 (\bar{\lambda} \psi_1 + 1)} + (\psi_1 \zeta^2 - \zeta^2 - \bar{\lambda} \psi_1 - 1)}{2 (\bar{\lambda} \psi_1 + 1)},
$$

and

$$
B_{\mathrm{lsamp}}(\zeta, \psi_1, \bar{\lambda}) = \frac{(\omega^3 - \omega^2) / \zeta^2 + \psi_1 \omega - \psi_1}{(\psi_1 - 1)\omega^3 + (1 - 3\psi_1)\omega^2 + 3\psi_1 \omega - \psi_1}.
$$

Then the large-sample limit $\psi_2 \to \infty$ of the asymptotic expected prediction error satisfies

$$
\lim_{\psi_2 \to \infty} \lim_{d \to \infty} \mathbb{E}\bigl[R_{\mathrm{RF}}(f_d, X, \Theta, \lambda)\bigr] = F_1^2 \, B_{\mathrm{lsamp}}(\zeta, \psi_1, \lambda / \mu_*^2) + F_*^2.
$$

## Depends on

- [Mei–Montanari proportional-limit risk for nonlinear Gaussian-process targets](mei-montanari-nonlinear-target-risk-asymptotics.md)
- [Coupled Stieltjes fixed-point equations for random-features ridge regression](stieltjes-self-consistent-equations-rf.md)

## Proof depends on

- [Coupled Stieltjes fixed-point equations for random-features ridge regression](stieltjes-self-consistent-equations-rf.md)
- [Marchenko–Pastur distribution and its Stieltjes transform](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-distribution.md)

## Sources

- S. Mei and A. Montanari, *The generalization error of random features regression: precise asymptotics and the double descent curve*, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, Section 5.2.3, Theorem 5, Equations (42)–(44). <https://doi.org/10.1002/cpa.22008>
