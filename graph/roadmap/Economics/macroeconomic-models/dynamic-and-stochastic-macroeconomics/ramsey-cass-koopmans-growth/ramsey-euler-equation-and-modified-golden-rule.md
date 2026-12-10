# Ramsey Euler equation and the modified golden rule

Along every interior optimal path of the discrete-time Ramsey–Cass–Koopmans economy, marginal utilities satisfy the neoclassical Euler equation, and the unique positive steady state sits strictly below the Solow golden-rule capital stock.

Let $(f, u, \beta, \delta)$ be a [Ramsey–Cass–Koopmans economy](ramsey-cass-koopmans-economy.md) with $\beta \in (0, 1)$ and $\delta \in (0, 1]$.

**Theorem (Stokey–Lucas–Prescott Section 5.1).**

1. **Intertemporal Euler equation:** Every interior optimal path $\{(c_t, k_t)\}_{t=0}^{\infty}$ with $c_t > 0$ and $k_t > 0$ satisfies, for all $t \ge 0$,

    $$
    u'(c_t) = \beta u'(c_{t+1}) \bigl(1 + f'(k_{t+1}) - \delta\bigr).
    $$

2. **Modified golden rule:** There exists a unique stationary interior allocation $(k^*, c^*) \in (0, \infty)^2$ satisfying both the resource constraint $c^* = f(k^*) - \delta k^*$ and the Euler equation; it is determined uniquely by

    $$
    f'(k^*) = \frac{1}{\beta} - 1 + \delta.
    $$

3. **Comparison with the golden rule:** Because $0 < \beta < 1$, we have $f'(k^*) > \delta = f'(k_{\mathrm{GR}})$, and strict concavity of $f$ implies $k^* < k_{\mathrm{GR}}$: discounting holds optimal steady-state capital strictly below the consumption-maximizing golden-rule stock.

**Proof sketch.** Perturbing $k_{t+1}$ by $\varepsilon$ while holding all other capital stocks fixed changes $c_t$ by $-\varepsilon$ and $c_{t+1}$ by $(f'(k_{t+1}) + 1 - \delta)\varepsilon + o(\varepsilon)$; differentiating $\beta^t u(c_t) + \beta^{t+1} u(c_{t+1})$ at $\varepsilon = 0$ gives the Euler equation without requiring $u$ to be bounded. At a positive steady state $u'(c^*) > 0$ cancels and leaves $f'(k^*) = 1/\beta - 1 + \delta$; the Inada conditions and $f'' < 0$ guarantee a unique positive root $k^* < k_{\mathrm{GR}}$, and $f(k^*)/k^* > f'(k^*) > \delta$ ensures $c^* > 0$.

## Depends on

- [Ramsey–Cass–Koopmans neoclassical optimal growth model](ramsey-cass-koopmans-economy.md)
- [Golden-rule condition on the marginal product](../../golden-rule-of-capital-accumulation/golden-rule-condition.md)

## Proof depends on

- [Ramsey–Cass–Koopmans neoclassical optimal growth model](ramsey-cass-koopmans-economy.md)
- [Consumption Euler equation at an interior optimum](../../two-period-consumption-and-the-euler-equation/euler-equation.md)
- [Golden-rule condition on the marginal product](../../golden-rule-of-capital-accumulation/golden-rule-condition.md)

## Sources

- Nancy L. Stokey, Robert E. Lucas Jr., and Edward C. Prescott, *Recursive Methods in Economic Dynamics*, Harvard University Press, 1989, [doi:10.2307/j.ctvjnrt76](https://doi.org/10.2307/j.ctvjnrt76), Section 2.1 (pp. 10–13) and Section 5.1 (pp. 102–108).
- David Cass, "Optimum Growth in an Aggregative Model of Capital Accumulation", *The Review of Economic Studies* 32(3):233–240, 1965, [doi:10.2307/2295827](https://doi.org/10.2307/2295827), Section 2 (pp. 235–238, continuous-time counterpart).
