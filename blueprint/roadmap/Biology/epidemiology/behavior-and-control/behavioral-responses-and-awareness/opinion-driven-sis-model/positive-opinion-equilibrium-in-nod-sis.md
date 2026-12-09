# Positive-opinion equilibrium in NOD-SIS

This page concerns the opinion-driven SIS (NOD-SIS) model at transmissibilities above the second threshold $\bar\beta^*$, with no upper bound on transmissibility. It asks whether the population then has an equilibrium at which it holds a nonzero, risk-seeking opinion.

**Model (NOD-SIS).** Let $p(t) \in [0,1]$ be the infected fraction of a well-mixed population and $x(t) \in [-1,1]$ its opinion on contact behaviour ($x < 0$: reduce contacts, risk aversion; $x > 0$: increase contacts, risk seeking; $x = 0$: baseline). With transmissibility $\bar\beta > 0$, recovery rate $\delta > 0$, opinion timescale $\tau_x > 0$, basal urgency $u_0 \ge 0$, infection feedback gain $k_p \ge 0$ and peer-pressure gain $k_x \ge 0$,

$$
\dot p = \bar\beta(1+x)(1-p)p - \delta p, \qquad
\tau_x \dot x = -x + \tanh\bigl((k_p p + k_x x^2 + u_0)\,x\bigr).
$$

Assume $u_0 < 1$ and $k_p + u_0 > 1$ (low basal urgency, but full infection pushes the population to form an opinion), and set $\bar\beta^* = \delta k_p/(k_p - 1 + u_0)$.

An opinionated equilibrium is an equilibrium $(p^*,x^*)$ with $x^* \ne 0$. Opinionated endemic equilibria are the roots of

$$
f_2(x) = \frac{1}{k_p}\Bigl(\frac{\operatorname{arctanh}(x)}{x} - k_x x^2 - u_0\Bigr) + \frac{\delta}{\bar\beta(1+x)} - 1, \qquad p^* = 1 - \frac{\delta}{\bar\beta(1+x^*)},
$$

and $f_2(0^+)$ denotes the limit of $f_2(x)$ as $x \to 0$ from above.

**Theorem.** Under $k_p + u_0 > 1$, for every $\bar\beta > \bar\beta^*$ one has $f_2(0^+) = (1-u_0)/k_p + \delta/\bar\beta - 1 < 0$ while $f_2(x) \to \infty$ as $x \to 1^-$, so an opinionated equilibrium with $x^* \in (0,1)$ exists.

## Depends on

None.

## Proof depends on

None.

## Expansion

Non-indifferent equilibria lie on the opinion nullcline $p = f_1(x) = \frac{1}{k_p}\bigl(\operatorname{arctanh}(x)/x - k_x x^2 - u_0\bigr)$ intersected with the infection nullcline $p = 1 - \delta/(\bar\beta(1+x))$.

## Sources

- Marcela Ordorica Arango, Anastasia Bizyaeva, Simon A. Levin and Naomi Ehrich Leonard, "Opinion-driven risk perception and reaction in SIS epidemics", 2025 American Control Conference (ACC) (2025), 4998–5003, <https://doi.org/10.23919/acc63710.2025.11107837>; arXiv:2410.12993, Section 4, subsection Weak Peer Pressure (discussion following Theorem 4.3).
