# Full self-financing with generalized demand

In the economy with [generalized aggregate demand with public debt](generalized-aggregate-demand-with-public-debt.md), suppose Assumptions 1 and 2 hold. For $\rho \in [0, 1)$ let $g(\rho) = 1 + \delta\beta\omega\rho/(1 - \beta\omega\rho)$ and,
where the denominator is nonzero,

$$h(\rho, \tau_d) = \frac{1 - \tau_d - \beta\rho}{\tau_y} - \frac{M_d - \tau_dM_yg(\rho)}{1 - M_y(1 - \tau_y)g(\rho)} .$$

**Theorem 3, for equilibria of the form (D.23).**

1. There is exactly one $\rho_d^{\mathrm{full}} \in (0, 1)$ with $1 - M_y(1 - \tau_y)g(\rho_d^{\mathrm{full}}) > 0$ and $h(\rho_d^{\mathrm{full}}, 0) = 0$.
2. For every sufficiently small $\tau_d > 0$ there are unique $\rho_d \in (0, 1)$, $\rho_\varepsilon$, $\chi_d$ and $\chi_\varepsilon$ such that the path with

    $$y_t = \chi_dd_t + \chi_\varepsilon\varepsilon_t,\qquad \mathbb E_t[d_{t+1}] = \rho_dd_t + \rho_\varepsilon\varepsilon_t,$$

    together with the Phillips curve and $d_0 = -\frac{D_{ss}}{Y_{ss}}\pi_0$, satisfies the demand relation and the government budget. They are continuous in $\tau_d$, $\chi_d, \chi_\varepsilon > 0$, and
    $\rho_d \to \rho_d^{\mathrm{full}}$ as $\tau_d \to 0$.

3. Along these paths, $\nu \to 1$ from below as $\tau_d \to 0$, and $\mathbb E_t[d_{t+k}] \to 0$ as $k \to \infty$.

The source states Theorem 3 for "the equilibrium degree of self-financing", and its proof (Appendix D.6) constructs an equilibrium of this form with $\chi_d, \chi_\varepsilon > 0$ and $\rho_d \in (0, 1)$, unique among such paths as in its footnote 24; this page states these equilibria and the limits. The source's extension to its variant fiscal rule, in its Additional Materials, is not stated here.

## Depends on

- [Generalized aggregate demand with public debt](generalized-aggregate-demand-with-public-debt.md)

## Proof depends on

- [Implicit function theorem](../../../../Analysis/real-functions/multivariable-calculus/implicit-function-theorem.md)

## Sources

- G.-M. Angeletos, C. Lian and C. K. Wolf, "Can deficits finance themselves?", *Econometrica* 92(5):1351–1390, 2024, <https://doi.org/10.3982/ECTA21791>, Section 4.1, equation (21) (p.1366), Section 5.2, Theorem 3 and footnote 24 (p.1377), and Supplemental Material, Appendix D.6, equations (D.23)–(D.26) and the proof (pp.22–23).
