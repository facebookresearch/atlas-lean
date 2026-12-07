# Self-financing falls with the survival rate

In the [New Keynesian economy with finite lives and public debt](new-keynesian-economy-with-finite-lives-and-public-debt.md), suppose $\tau_y > 0$ and $\kappa \ge 0$, let fiscal policy follow the baseline rule with a
given adjustment speed $\tau_d \in (0, 1)$, and write $D = D_{ss}/Y_{ss} > 0$. For $\omega \in (0, 1)$ let $\chi$ and $\rho_d$ be the coefficients of the [unique bounded equilibrium](unique-bounded-equilibrium-with-deficit-shocks.md),
and $\nu$ the degree of self-financing of [self-financing rises to one as fiscal adjustment is delayed](degree-of-self-financing-and-fiscal-delay.md).

**Proposition 3, baseline rule.** $\nu$ is strictly decreasing in $\omega$ on $(0, 1)$: for a given delay in fiscal adjustment, a larger departure from the
permanent-income benchmark yields larger self-financing.

*Proof.*

- *The stable root.* By the source's equation (D.12), derived in its proof of Proposition 1, $\rho_d = f(a, b)$ with

    $$f(a, b) = \frac{a + b + 1 - \sqrt{(a + b - 1)^2 + 4b}}{2},\qquad a = \frac{1 - \tau_d}{\beta},\qquad b = \frac{1 - \beta\omega}{\beta\omega}\tau_y(1 - \omega) .$$

- *$\rho_d$ increases with $\omega$.* With $Q = (a + b - 1)^2 + 4b$,

    $$\frac{\partial f}{\partial b} = \frac12\Bigl(1 - \frac{a + b + 1}{\sqrt Q}\Bigr) < 0,$$

    because $(a + b + 1)^2 = (a + b - 1)^2 + 4(a + b) > Q$ as $a > 0$. Here $a$ does not depend on $\omega$, and $b$ is strictly decreasing in $\omega$, as a product of the positive
    strictly decreasing factors $(1 - \beta\omega)/\omega$ and $1 - \omega$. So $\rho_d$ is strictly increasing in $\omega$.

- *$\chi$ decreases with $\omega$.* By the second equation for $\rho_d$ on the equilibrium page, $\chi = (1 - \tau_d - \beta\rho_d)/\tau_y$, which is strictly decreasing in $\omega$.
- *$\nu$ decreases with $\omega$.* Along the equilibrium, $\mathbb E_0[y_k] = \chi\rho_d^k(d_0 + \varepsilon_0)$ and $\pi_0 = \kappa\chi(d_0 + \varepsilon_0)/(1 - \beta\rho_d)$, and $d_0 = -D\pi_0$. With $X = \chi/(1 - \beta\rho_d)$, this gives
    $d_0 + \varepsilon_0 = \varepsilon_0/(1 + \kappa DX)$ and

    $$\nu = \frac{(\tau_y + \kappa D)X}{1 + \kappa DX} .$$

    Since $1 - \beta\rho_d = \tau_d + \tau_y\chi$, $X = \chi/(\tau_d + \tau_y\chi)$ is strictly increasing in $\chi$, and $\nu$ is strictly increasing in $X$. Hence $\nu$ is strictly decreasing in $\omega$. $\square$

The source states Proposition 3 for its baseline and variant fiscal rules and proves it in its Supplemental Material, Appendix D.4, by these steps; this
page states the baseline rule. The variant rule, with its equilibrium characterization in the source's Appendix A.3, and the source's discussion of the
limit $\omega \to 1$ are not stated here.

## Depends on

- [New Keynesian economy with finite lives and public debt](new-keynesian-economy-with-finite-lives-and-public-debt.md)
- [Unique bounded equilibrium with deficit shocks](unique-bounded-equilibrium-with-deficit-shocks.md)
- [Self-financing rises to one as fiscal adjustment is delayed](degree-of-self-financing-and-fiscal-delay.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos, C. Lian and C. K. Wolf, "Can deficits finance themselves?", *Econometrica* 92(5):1351–1390, 2024, <https://doi.org/10.3982/ECTA21791>, Section 4.4, Proposition 3 (p.1374), and Supplemental Material, Appendix D.1, equations (D.3)–(D.5), Appendix D.2, equations (D.8)–(D.12), and Appendix D.4 (pp.14–18).
