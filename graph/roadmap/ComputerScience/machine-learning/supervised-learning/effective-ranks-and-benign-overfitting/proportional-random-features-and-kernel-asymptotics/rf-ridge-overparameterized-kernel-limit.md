# Infinite-width limit of random-features ridge regression

Taking the overparameterization ratio $\psi_1 = N/d \to \infty$ in Mei–Montanari's proportional-limit expected risk at fixed sample ratio $\psi_2 = n/d$ and $\lambda > 0$ yields the closed-form wide-limit bias and variance functions $B_{\mathrm{wide}}$ and $V_{\mathrm{wide}}$ parameterized by a single quadratic root $\omega$.

Under the assumptions of Mei–Montanari Theorem 2 with $\psi_2 \in (0, \infty)$, $\zeta = \mu_1 / \mu_* > 0$, and $\lambda > 0$ (setting $\bar{\lambda} = \lambda / \mu_*^2$), define (Mei–Montanari Section 5.2.2, Theorem 4, Equations (33)–(36))

$$
\omega = -\frac{\sqrt{(\psi_2 \zeta^2 - \zeta^2 - \bar{\lambda} \psi_2 - 1)^2 + 4 \psi_2 \zeta^2 (\bar{\lambda} \psi_2 + 1)} + (\psi_2 \zeta^2 - \zeta^2 - \bar{\lambda} \psi_2 - 1)}{2 (\bar{\lambda} \psi_2 + 1)},
$$

and $D(\omega) = (\psi_2 - 1)\omega^3 + (1 - 3\psi_2)\omega^2 + 3\psi_2 \omega - \psi_2$. Define $B_{\mathrm{wide}}(\zeta, \psi_2, \bar{\lambda}) = (\psi_2 \omega - \psi_2)/D(\omega)$ and $V_{\mathrm{wide}}(\zeta, \psi_2, \bar{\lambda}) = (\omega^3 - \omega^2)/D(\omega)$. Then the large-width limit $\psi_1 \to \infty$ of the asymptotic expected prediction error equals

$$
\lim_{\psi_1 \to \infty} \lim_{d \to \infty} \mathbb{E}\bigl[R_{\mathrm{RF}}(f_d, X, \Theta, \lambda)\bigr] = F_1^2 \, B_{\mathrm{wide}}(\zeta, \psi_2, \lambda / \mu_*^2) + (\tau^2 + F_*^2) \, V_{\mathrm{wide}}(\zeta, \psi_2, \lambda / \mu_*^2) + F_*^2.
$$

Even as width $\psi_1 \to \infty$, at proportional sample size $n/d \to \psi_2$ the limiting risk retains the full nonlinear error floor $F_*^2$ because only the linear component of $f_d$ is learned in this scaling.

## Depends on

- [Mei–Montanari proportional-limit risk for nonlinear Gaussian-process targets](mei-montanari-nonlinear-target-risk-asymptotics.md)
- [Coupled Stieltjes fixed-point equations for random-features ridge regression](stieltjes-self-consistent-equations-rf.md)

## Proof depends on

- [Coupled Stieltjes fixed-point equations for random-features ridge regression](stieltjes-self-consistent-equations-rf.md)

## Sources

- S. Mei and A. Montanari, *The generalization error of random features regression: precise asymptotics and the double descent curve*, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, Section 5.2.2, Theorem 4, Equations (33)–(36). <https://doi.org/10.1002/cpa.22008>
