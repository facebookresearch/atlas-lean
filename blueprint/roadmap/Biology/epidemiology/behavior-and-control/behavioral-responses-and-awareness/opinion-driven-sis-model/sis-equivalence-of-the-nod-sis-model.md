# SIS equivalence of the NOD-SIS model

This page concerns the opinion-driven SIS (NOD-SIS) model under bounded transmissibility, weak peer pressure and low basal urgency. It asks whether the coupling of opinion and infection creates steady states beyond those of the standard SIS model.

**Model (NOD-SIS).** Let $p(t) \in [0,1]$ be the infected fraction of a well-mixed population and $x(t) \in [-1,1]$ its opinion on contact behaviour ($x < 0$: reduce contacts, risk aversion; $x > 0$: increase contacts, risk seeking; $x = 0$: baseline). With transmissibility $\bar\beta > 0$, recovery rate $\delta > 0$, opinion timescale $\tau_x > 0$, basal urgency $u_0 \ge 0$, infection feedback gain $k_p \ge 0$ and peer-pressure gain $k_x \ge 0$,

$$
\dot p = \bar\beta(1+x)(1-p)p - \delta p, \qquad
\tau_x \dot x = -x + \tanh\bigl((k_p p + k_x x^2 + u_0)\,x\bigr).
$$

Assume $u_0 < 1$ and $k_p + u_0 > 1$ (low basal urgency, but full infection pushes the population to form an opinion).

The indifferent equilibria are $(0,0)$ (indifferent infection-free) and $(1 - \delta/\bar\beta, 0)$ (indifferent endemic); these are the equilibria of the standard SIS model with opinion $x = 0$.

**Theorem.** If $\bar\beta, \delta \in (0,1)$, $k_p, k_x, u_0 \in [0,1]$ (in particular $k_p \le 1$), with weak peer pressure $k_x < 1/3$, and $u_0$ is sufficiently small, the indifferent equilibria $(0,0)$ and $(1 - \delta/\bar\beta, 0)$ are the only equilibria, so steady states coincide with those of the SIS model.

## Depends on

- [Threshold theorem for the SIS model](../../../sir-seir-and-sis-models/sis-epidemic-model/deriv-infected-pos-iff.md)

## Proof depends on

- [Transcritical threshold of the NOD-SIS model](transcritical-threshold-of-the-nod-sis-model.md)

## Expansion

Non-indifferent equilibria lie on the opinion nullcline $p = f_1(x) = \frac{1}{k_p}\bigl(\operatorname{arctanh}(x)/x - k_x x^2 - u_0\bigr)$, which is convex and positive for $k_x < 1/3$, intersected with the infection nullcline $p = 1 - \delta/(\bar\beta(1+x))$; small $u_0$ lifts $f_1$ above it.

## Sources

- Marcela Ordorica Arango, Anastasia Bizyaeva, Simon A. Levin and Naomi Ehrich Leonard, "Opinion-driven risk perception and reaction in SIS epidemics", 2025 American Control Conference (ACC) (2025), 4998–5003, <https://doi.org/10.23919/acc63710.2025.11107837>; arXiv:2410.12993, Theorem 4.2.
