# Investment subsidies and the political economy trap

In the setting of [growth-maximizing strategy and leapfrogging](growth-maximizing-strategy-and-leapfrogging.md), with $\Psi_1$, $\Psi_0$, $\hat a$ and $\tilde\delta(\mu)$ as there:

1. *Investment subsidy.* If the government pays a fraction $\tau \in [0, 1)$ of investment costs, the source's switching threshold is

    $$\tilde a_r(\mu, \delta, \tau) = \frac{\bigl[(1-\mu)(1-\sigma) + \frac{1+r}{1+g}\mu\sigma\bigr]\eta - \frac{(1-\phi)\kappa(1-\tau)}{\delta N}}{(1-\mu)\sigma\lambda\gamma} .$$

    Then $\tilde a_r(\mu, \delta, \tau) = \hat a$ if and only if $\tau = \tilde\tau = 1 - \delta/\tilde\delta(\mu)$. So a subsidy in $[0, 1)$ moves the equilibrium switch to the growth-maximizing point exactly when
    $\delta \le \tilde\delta(\mu)$, that is, when $a_r(\mu, \delta) \le \hat a$.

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

*Proof.*

*Part 1.* $\tilde a_r = \hat a$ reads $\kappa(1-\phi)(1-\tau)/(\delta N) = \frac{1+r}{1+g}\mu\sigma\eta$, which is $1 - \tau = \delta/\tilde\delta(\mu)$.

*Part 2, thresholds.* For $d \in \{\underline\delta, \bar\delta\}$ the bribery condition is

$$d(1-\mu)\sigma N\eta \ge \bigl(h - \lambda\gamma d(1-\mu)\sigma N\bigr)a_{t-1} ,$$

with positive coefficient on the right. Its
threshold $d(1-\mu)\sigma N\eta/(h - \lambda\gamma d(1-\mu)\sigma N)$ increases in $d$ and decreases in $h$.

*Dynamics.* $\Psi_1$ and $\Psi_0$ are increasing affine maps with fixed points $a_{\mathrm{trap}}$ and $1$. Their slopes are below one: $\Psi_0(1) = 1$ with intercept
$(\lambda + \sigma + (1-\lambda)\sigma)\eta/(2(1+g)) > 0$, and the slope of $\Psi_1$ is smaller than that of $\Psi_0$ because $\sigma(1-\lambda) > 0$. So $\Psi_1(a) - a$ has the sign of
$a_{\mathrm{trap}} - a$, and $\Psi_0(a) > a$ for $a < 1$.

*Case 1.*

- $a_0 \le a_H$ makes the condition hold for either $\delta_0$, so $\delta_1 = \bar\delta$; similarly at every later date the condition will hold, since $a_t \le a_L$.
- While $\delta = \bar\delta$ and $a \le a_r(\mu, \bar\delta)$, the economy follows $\Psi_1$. From $a_0 < a_{\mathrm{trap}}$, $\Psi_1$ increases $a$ monotonically to $a_{\mathrm{trap}}$, staying below
    $a_{\mathrm{trap}} < a_L \le a_r(\mu, \bar\delta)$. By induction $\delta_t = \bar\delta$ and $a_t = \Psi_1(a_{t-1})$ for all $t$.

*Case 2.*

- $a_0 > a_L > a_H$ fails the condition for either $\delta_0$, so $\delta_1 = \underline\delta$.
- Since $a_0 > a_r(\mu, \underline\delta)$, the economy follows $\Psi_0$, which increases $a$ toward $1$. So $a_t > a_L$, the condition keeps failing, and the
    same holds at every date.

*Case 3.*

- *With $\bar\delta$.* $a_0 \le a_L$ keeps $\bar\delta$. Since $a_0 \le a_L \le a_r(\mu, \bar\delta)$, the economy follows $\Psi_1$, which moves $a$ monotonically toward $a_{\mathrm{trap}}$ and keeps it
    between $a_0$ and $a_{\mathrm{trap}}$, hence $\le a_L$. By induction $\bar\delta$ persists and $a_t \to a_{\mathrm{trap}}$.

- *With $\underline\delta$.* $a_0 > a_H$ keeps $\underline\delta$. Under $\underline\delta$ the economy follows $\Psi_1$ while $a \le a_r(\mu, \underline\delta)$, which increases $a$ because $a_r(\mu, \underline\delta) < a_{\mathrm{trap}}$, and $\Psi_0$
    afterwards, which also increases it. So $a_t$ is increasing, stays above $a_H$, crosses $a_r(\mu, \underline\delta)$ in finitely many steps, and converges to $1$. $\square$

The source states part 1, the bribery condition (30), the thresholds (31) and the three cases in Section 5. The inequality $a_L \le a_r(\mu, \bar\delta)$ and the explicit
timing above are this page's formalization. The derivation of $\tilde a_r$ under the subsidy is taken from the source as given. The proofs are this page's own.

## Depends on

- [Growth-maximizing strategy and leapfrogging](growth-maximizing-strategy-and-leapfrogging.md)
- [Equilibrium dynamics and the non-convergence trap](equilibrium-dynamics-and-non-convergence-trap.md)

## Proof depends on

None.

## Sources

- D. Acemoglu, P. Aghion and F. Zilibotti, "Distance to frontier, selection, and economic growth", *Journal of the European Economic Association* 4(1):37–74, 2006, <https://doi.org/10.1162/jeea.2006.4.1.37>, Section 5.1 and Section 5.2, equations (30)–(31) (printed pp.63–67).
