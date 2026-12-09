# Second transcritical bifurcation in NOD-SIS

This page concerns the opinion-driven SIS (NOD-SIS) model above the epidemic threshold, at transmissibilities where opinionated endemic equilibria exist. It asks what happens to the indifferent endemic equilibrium, where the population holds no opinion, as transmissibility grows.

**Model (NOD-SIS).** Let $p(t) \in [0,1]$ be the infected fraction of a well-mixed population and $x(t) \in [-1,1]$ its opinion on contact behaviour ($x < 0$: reduce contacts, risk aversion; $x > 0$: increase contacts, risk seeking; $x = 0$: baseline). With transmissibility $\bar\beta > 0$, recovery rate $\delta > 0$, opinion timescale $\tau_x > 0$, basal urgency $u_0 \ge 0$, infection feedback gain $k_p \ge 0$ and peer-pressure gain $k_x \ge 0$,

$$
\dot p = \bar\beta(1+x)(1-p)p - \delta p, \qquad
\tau_x \dot x = -x + \tanh\bigl((k_p p + k_x x^2 + u_0)\,x\bigr).
$$

Assume weak peer pressure, $k_x < 1/3$, and $u_0 < 1$ and $k_p + u_0 > 1$ (low basal urgency, but full infection pushes the population to form an opinion), and set $\bar\beta^* = \delta k_p/(k_p - 1 + u_0)$.

The indifferent endemic equilibrium is $(1 - \delta/\bar\beta, 0)$. Opinionated endemic equilibria $(p^*,x^*)$, $x^* \ne 0$, are the roots of

$$
f_2(x) = \frac{1}{k_p}\Bigl(\frac{\operatorname{arctanh}(x)}{x} - k_x x^2 - u_0\Bigr) + \frac{\delta}{\bar\beta(1+x)} - 1, \qquad p^* = 1 - \frac{\delta}{\bar\beta(1+x^*)}.
$$

When $f_2$ has exactly two roots $x^*_- \le x^*_+$, write $p^*_\pm = 1 - \delta/(\bar\beta(1+x^*_\pm))$. The risk-averse equilibrium is $\mathrm{OEE}^- = (p^*_-, x^*_-)$.

**Theorem.** If the peer pressure is weak, $k_x < 1/3$, $f_2$ has exactly two roots $x^*_- \le x^*_+$ and $\bar\beta^* < 1$, a second transcritical bifurcation occurs at $\bar\beta = \bar\beta^*$, where the indifferent endemic equilibrium passes its stability to the risk-averse equilibrium $\mathrm{OEE}^- = (p^*_-, x^*_-)$.

## Depends on

- [Transcritical threshold of the NOD-SIS model](transcritical-threshold-of-the-nod-sis-model.md)

## Proof depends on

None.

## Expansion

Linearizing at the indifferent endemic point gives eigenvalues $\delta - \bar\beta$ and $\bigl(u_0 - 1 + k_p(1 - \delta/\bar\beta)\bigr)/\tau_x$, which changes sign at $\bar\beta^*$. Lyapunov–Schmidt reduction onto the null direction gives a nondegenerate transcritical normal form there.

## Sources

- Marcela Ordorica Arango, Anastasia Bizyaeva, Simon A. Levin and Naomi Ehrich Leonard, "Opinion-driven risk perception and reaction in SIS epidemics", 2025 American Control Conference (ACC) (2025), 4998–5003, <https://doi.org/10.23919/acc63710.2025.11107837>; arXiv:2410.12993, Theorem 4.3.
