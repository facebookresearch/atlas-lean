# Generalized aggregate demand with public debt

This page records the source's generalization of the demand block of the [New Keynesian economy with finite lives and public debt](new-keynesian-economy-with-finite-lives-and-public-debt.md).

**Demand.** Aggregate consumption depends on real public debt $d_t$ and on current and expected future disposable income,

$$c_t = M_d\,d_t + M_y\Bigl((y_t - t_t) + \delta\,\mathbb E_t\Bigl[\sum_{k\ge1}(\beta\omega)^k(y_{t+k} - t_{t+k})\Bigr]\Bigr),$$

with marginal propensities $M_y, M_d \in (0, 1)$, $M_d \le M_y$, a constant discount factor $\delta \in [0, 1]$, $\omega \in [0, 1]$ and $\beta \in (0, 1)$. Market clearing is $c_t = y_t$. For
$M_d = M_y = 1 - \beta\omega$ and $\delta = 1$ this is the demand relation of the baseline economy.

**The rest of the economy.** Taxes follow the baseline fiscal rule $t_t = \tau_yy_t + \tau_d(d_t + \varepsilon_t) - \varepsilon_t$ with $\tau_y \in (0, 1]$ and $\tau_d \in [0, 1)$, real debt
evolves by the government budget

$$d_{t+1} = \beta^{-1}(d_t - t_t) - \frac{D_{ss}}{Y_{ss}}\bigl(\pi_{t+1} - \mathbb E_t[\pi_{t+1}]\bigr),$$

inflation follows the Phillips curve $\pi_t = \kappa y_t + \beta\mathbb E_t[\pi_{t+1}]$ with $\kappa \ge 0$, and $d_0 = -\frac{D_{ss}}{Y_{ss}}\pi_0$, as in the baseline economy.

**Assumptions.**

- *Assumption 1 (discounting).* $\omega < 1$.
- *Assumption 2 (front-loading).*

    $$M_d + \frac{1 - \beta}{\tau_y}(1 - \tau_y)M_y\Bigl(1 + \delta\sum_{k\ge1}(\beta\omega)^k\Bigr) > \frac{1 - \beta}{\tau_y} .$$

The source also states that Assumption 2 holds for all $\tau_y \in (0, 1]$ exactly when $M_d > 1 - \beta$ and $M_y(1 + \delta\beta\omega/(1 - \beta\omega)) \ge 1$, and gives examples of models nested in
this demand relation, including cognitive discounting; these are not stated here.

## Depends on

- [New Keynesian economy with finite lives and public debt](new-keynesian-economy-with-finite-lives-and-public-debt.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos, C. Lian and C. K. Wolf, "Can deficits finance themselves?", *Econometrica* 92(5):1351–1390, 2024, <https://doi.org/10.3982/ECTA21791>, Section 5.2, equations (29)–(32) and Assumptions 1–2 (pp.1376–1377), and Section 3, the government budget and the Phillips curve as on the linked page.
