# Risk-seeking/risk-averse bistability in NOD-SIS

This page concerns the opinion-driven SIS (NOD-SIS) model under weak peer pressure at high transmissibility, where two opinionated endemic equilibria exist. It asks which steady state a population reaches from a given initial opinion, and how that state's prevalence compares with the standard SIS endemic level.

**Model (NOD-SIS).** Let $p(t) \in [0,1]$ be the infected fraction of a well-mixed population and $x(t) \in [-1,1]$ its opinion on contact behaviour ($x < 0$: reduce contacts, risk aversion; $x > 0$: increase contacts, risk seeking; $x = 0$: baseline). With transmissibility $\bar\beta > 0$, recovery rate $\delta > 0$, opinion timescale $\tau_x > 0$, basal urgency $u_0 \ge 0$, infection feedback gain $k_p \ge 0$ and peer-pressure gain $k_x \ge 0$,

$$
\dot p = \bar\beta(1+x)(1-p)p - \delta p, \qquad
\tau_x \dot x = -x + \tanh\bigl((k_p p + k_x x^2 + u_0)\,x\bigr).
$$

The square $\Omega = [0,1]\times[-1,1]$ is positively invariant. Assume $u_0 < 1$ and $k_p + u_0 > 1$ (low basal urgency, but full infection pushes the population to form an opinion), and set $\bar\beta^* = \delta k_p/(k_p - 1 + u_0)$.

The indifferent equilibria are $(0,0)$ (indifferent infection-free) and $(1 - \delta/\bar\beta, 0)$ (indifferent endemic). The SIS endemic level is $1 - \delta/\bar\beta$. Opinionated endemic equilibria $(p^*,x^*)$, $x^* \ne 0$, are the roots of

$$
f_2(x) = \frac{1}{k_p}\Bigl(\frac{\operatorname{arctanh}(x)}{x} - k_x x^2 - u_0\Bigr) + \frac{\delta}{\bar\beta(1+x)} - 1, \qquad p^* = 1 - \frac{\delta}{\bar\beta(1+x^*)}.
$$

When $f_2$ has exactly two roots $x^*_- \le x^*_+$, write $p^*_\pm = 1 - \delta/(\bar\beta(1+x^*_\pm))$. The risk-seeking equilibrium is $\mathrm{OEE}^+ = (p^*_+, x^*_+)$, and the risk-averse equilibrium is $\mathrm{OEE}^- = (p^*_-, x^*_-)$. Here $\{x > 0\}$ denotes the set of points $(p,x) \in \Omega$ with $x > 0$.

**Theorem.** If the peer pressure is weak, $k_x < 1/3$, $f_2$ has exactly two roots $x^*_- \le x^*_+$, $\bar\beta^* < 1$ and $\bar\beta > \bar\beta^*$, then there are exactly four equilibria; the sign of the opinion is preserved, and every trajectory starting in the interior of $\{x > 0\}$ converges to the risk-seeking equilibrium $\mathrm{OEE}^+$. Moreover $p^*_- \le 1 - \frac{\delta}{\bar\beta} \le p^*_+$, so risk seeking raises and risk aversion lowers endemic prevalence relative to the SIS endemic level.

## Depends on

- [Threshold theorem for the SIS model](../../../sir-seir-and-sis-models/sis-epidemic-model/deriv-infected-pos-iff.md)

## Proof depends on

- [Transcritical threshold of the NOD-SIS model](transcritical-threshold-of-the-nod-sis-model.md)
- [Second transcritical bifurcation in NOD-SIS](second-transcritical-bifurcation-in-nod-sis.md)

## Expansion

For $k_x < 1/3$ the opinion nullcline $p = f_1(x) = \frac{1}{k_p}\bigl(\operatorname{arctanh}(x)/x - k_x x^2 - u_0\bigr)$ is convex and positive, so no opinionated infection-free equilibria exist and the only non-indifferent equilibria are the roots of $f_2$. The line $x = 0$ is invariant, so the half-squares $x > 0$ and $x < 0$ are forward invariant. On $x \ge 0$ the off-diagonal Jacobian entries $\bar\beta(1-p)p$ and $\frac{k_p}{\tau_x}x\,\mathrm{sech}^2(\cdot)$ are nonnegative, so the flow is cooperative there and bounded trajectories converge to equilibria. The prevalence ordering follows from $p^* = 1 - \delta/(\bar\beta(1+x^*))$ being increasing in $x^*$.

## Sources

- Marcela Ordorica Arango, Anastasia Bizyaeva, Simon A. Levin and Naomi Ehrich Leonard, "Opinion-driven risk perception and reaction in SIS epidemics", 2025 American Control Conference (ACC) (2025), 4998–5003, <https://doi.org/10.23919/acc63710.2025.11107837>; arXiv:2410.12993, Corollary 4.1.
