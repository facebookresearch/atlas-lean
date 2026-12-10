# Nonlinear target components act as effective additive white noise

In the proportional regime $n, N \asymp d$, the variance $F_*^2$ of a Gaussian-process nonlinear target component enters Mei–Montanari's limiting expected risk identically to an additive noise variance increase from $\tau^2$ to $\tau^2 + F_*^2$ plus the constant shift $F_*^2$.

Under the hypotheses of Mei–Montanari Theorem 2 on $\mathbb{S}^{d-1}(\sqrt{d})$ with $N/d \to \psi_1 \in (0, \infty)$, $n/d \to \psi_2 \in (0, \infty)$, linear signal energy $F_1^2 \ge 0$, nonlinear Gaussian-process energy $F_*^2 \ge 0$, label noise variance $\tau^2 \ge 0$, and ridge parameter $\lambda > 0$, denote the asymptotic expected risk by $\mathscr{R}_{\mathrm{nonlin}}(F_1^2, F_*^2, \tau^2)$ and the linear-target asymptotic risk ($F_*^2 = 0$) by $\mathscr{R}_{\mathrm{lin}}(F_1^2, \tau^2)$.

Then (Mei–Montanari Theorem 2 and Remark 5) the nonlinear target energy obeys the exact noise-equivalence identity

$$
\mathscr{R}_{\mathrm{nonlin}}(F_1^2, F_*^2, \tau^2) = F_*^2 + \mathscr{R}_{\mathrm{lin}}(F_1^2, \tau^2 + F_*^2).
$$

For the ridgeless limit, Theorem 3 gives $\lim_{\lambda \to 0} \lim_{d \to \infty} \mathbb{E}[R_{\mathrm{RF}}(f_d, X, \Theta, \lambda)] = F_1^2 \mathscr{B}_{\mathrm{rless}}(\zeta, \psi_1, \psi_2) + (\tau^2 + F_*^2) \mathscr{V}_{\mathrm{rless}}(\zeta, \psi_1, \psi_2) + F_*^2$, and Proposition 5.1(2) gives $\mathscr{B}_{\mathrm{rless}}(\zeta, \psi_2, \psi_2) = \mathscr{V}_{\mathrm{rless}}(\zeta, \psi_2, \psi_2) = \infty$ for $\zeta \in (0, \infty)$.

## Depends on

- [Mei–Montanari proportional-limit risk for nonlinear Gaussian-process targets](mei-montanari-nonlinear-target-risk-asymptotics.md)

## Proof depends on

- [Mei–Montanari proportional-limit risk for nonlinear Gaussian-process targets](mei-montanari-nonlinear-target-risk-asymptotics.md)

## Sources

- S. Mei and A. Montanari, *The generalization error of random features regression: precise asymptotics and the double descent curve*, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, Theorem 2, Remark 5, Theorem 3, and Proposition 5.1(2). <https://doi.org/10.1002/cpa.22008>
