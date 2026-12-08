# Investment subsidies and the political economy trap

In the setting of [growth-maximizing strategy and leapfrogging](growth-maximizing-strategy-and-leapfrogging.md), with $\Psi_1$, $\Psi_0$, $\hat a$ and $\tilde\delta(\mu)$ as there:

1. *Investment subsidy.* If the government pays a fraction $\tau \in [0, 1)$ of investment costs, the source's switching threshold is

    $$\tilde a_r(\mu, \delta, \tau) = \frac{\bigl[(1-\mu)(1-\sigma) + \frac{1+r}{1+g}\mu\sigma\bigr]\eta - \frac{(1-\phi)\kappa(1-\tau)}{\delta N}}{(1-\mu)\sigma\lambda\gamma} .$$

    For an equilibrium with $a_r(\mu, \delta) < \hat a$, a subsidy rate $\tilde\tau$ with $\tilde a_r(\mu, \delta, \tilde\tau) = \hat a$ makes the economy switch out of the investment-based strategy exactly at $\hat a$.

2. *Political economy trap.* Let competition take two values $\underline\delta < \bar\delta$ in $(\delta_L, \delta_H)$ with $a_r(\mu, \underline\delta) < a_{\mathrm{trap}} < a_r(\mu, \bar\delta)$. Let $h > \lambda\gamma\bar\delta(1-\mu)\sigma N$. Policy
    and proximity evolve by

    $$\delta_t = \begin{cases}\bar\delta & \text{if } \delta_{t-1}(1-\mu)\sigma N(\eta + \lambda\gamma a_{t-1}) \ge ha_{t-1},\\ \underline\delta & \text{otherwise,}\end{cases}\qquad a_t = \begin{cases}\Psi_1(a_{t-1}) & \text{if } a_{t-1} \le a_r(\mu, \delta_t),\\ \Psi_0(a_{t-1}) & \text{if } a_{t-1} > a_r(\mu, \delta_t).\end{cases}$$

    Let

    $$a_L = \frac{\bar\delta(1-\mu)\sigma N\eta}{h - \lambda\gamma\bar\delta(1-\mu)\sigma N},\qquad a_H = \frac{\underline\delta(1-\mu)\sigma N\eta}{h - \lambda\gamma\underline\delta(1-\mu)\sigma N} .$$

    Then $0 < a_H < a_L$, both decrease in $h$, and the bribery condition holds with $\delta_{t-1} = \bar\delta$ exactly when $a_{t-1} \le a_L$, and with $\underline\delta$ exactly when $a_{t-1} \le a_H$.
    Suppose $a_H < a_{\mathrm{trap}} < a_L \le a_r(\mu, \bar\delta)$ and $a_0 < 1$.

    1. If $a_0 < a_H$, then $\delta_t = \bar\delta$ for all $t \ge 1$ and $a_t \to a_{\mathrm{trap}}$.
    2. If $a_0 > a_L$, then $\delta_t = \underline\delta$ for all $t \ge 1$ and $a_t \to 1$.
    3. If $a_H < a_0 < a_L$, then $\delta_0 = \bar\delta$ leads to $\delta_t = \bar\delta$ for all $t$ and $a_t \to a_{\mathrm{trap}}$, while $\delta_0 = \underline\delta$ leads to $\delta_t = \underline\delta$ for all $t$ and $a_t \to 1$.

The source states part 1, the bribery condition (30), the thresholds (31) and the three cases in Section 5. The inequality $a_L \le a_r(\mu, \bar\delta)$ and the explicit timing in part 2 are assumptions of this page. The derivation of $\tilde a_r$ under the subsidy is taken from the source as given.

## Depends on

- [Growth-maximizing strategy and leapfrogging](growth-maximizing-strategy-and-leapfrogging.md)
- [Equilibrium dynamics and the non-convergence trap](equilibrium-dynamics-and-non-convergence-trap.md)

## Proof depends on

None.

## Sources

- D. Acemoglu, P. Aghion and F. Zilibotti, "Distance to frontier, selection, and economic growth", *Journal of the European Economic Association* 4(1):37–74, 2006, <https://doi.org/10.1162/jeea.2006.4.1.37>, Section 5.1 and Section 5.2, equations (30)–(31) (printed pp.63–67).
