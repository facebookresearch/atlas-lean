# Transcritical threshold of the NOD-SIS model

This page concerns the indifferent equilibria, where the opinion is zero, of the opinion-driven SIS (NOD-SIS) model. In this model a population's opinion on contact behaviour feeds back on SIS transmission. The page asks how the stability of these equilibria depends on transmissibility relative to the recovery rate.

**Model (NOD-SIS).** Let $p(t) \in [0,1]$ be the infected fraction of a well-mixed population and $x(t) \in [-1,1]$ its opinion on contact behaviour ($x < 0$: reduce contacts, risk aversion; $x > 0$: increase contacts, risk seeking; $x = 0$: baseline). With transmissibility $\bar\beta > 0$, recovery rate $\delta > 0$, opinion timescale $\tau_x > 0$, basal urgency $u_0 \ge 0$, infection feedback gain $k_p \ge 0$ and peer-pressure gain $k_x \ge 0$,

$$
\dot p = \bar\beta(1+x)(1-p)p - \delta p, \qquad
\tau_x \dot x = -x + \tanh\bigl((k_p p + k_x x^2 + u_0)\,x\bigr).
$$

Assume $u_0 < 1$ and $k_p + u_0 > 1$ (low basal urgency, but full infection pushes the population to form an opinion), and set $\bar\beta^* = \delta k_p/(k_p - 1 + u_0)$.

**Theorem.** $(0,0)$ (indifferent infection-free) and $(1 - \delta/\bar\beta, 0)$ (indifferent endemic) are equilibria. The infection-free one is locally exponentially stable for $\bar\beta < \delta$ and unstable for $\bar\beta > \delta$; the indifferent endemic one is locally exponentially stable for $\delta < \bar\beta < \bar\beta^*$ and unstable for $\bar\beta > \bar\beta^*$. At $\bar\beta = \delta$ they exchange stability in a transcritical bifurcation, as in the standard SIS model.

## Depends on

- [Threshold theorem for the SIS model](../../../sir-seir-and-sis-models/sis-epidemic-model/deriv-infected-pos-iff.md)

## Proof depends on

None.

## Expansion

Linearizing at $(0,0)$ gives eigenvalues $\bar\beta - \delta$ and $(u_0 - 1)/\tau_x$, and at the indifferent endemic point $\delta - \bar\beta$ and $\bigl(u_0 - 1 + k_p(1 - \delta/\bar\beta)\bigr)/\tau_x$, which changes sign at $\bar\beta^*$. Lyapunov–Schmidt reduction onto the null direction gives a nondegenerate transcritical normal form at $(0,0)$, $\bar\beta = \delta$.

## Sources

- Marcela Ordorica Arango, Anastasia Bizyaeva, Simon A. Levin and Naomi Ehrich Leonard, "Opinion-driven risk perception and reaction in SIS epidemics", 2025 American Control Conference (ACC) (2025), 4998–5003, <https://doi.org/10.23919/acc63710.2025.11107837>; arXiv:2410.12993, Theorem 4.1.
