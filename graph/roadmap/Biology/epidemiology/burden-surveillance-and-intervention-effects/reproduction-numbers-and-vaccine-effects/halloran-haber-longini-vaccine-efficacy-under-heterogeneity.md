# Halloran–Haber–Longini vaccine efficacy under heterogeneity

Under constant force of infection, a leaky vaccine has constant hazard-ratio efficacy but declining cumulative-incidence efficacy, while an all-or-nothing vaccine has constant cumulative-incidence efficacy but rising hazard-based efficacy, so the time course of estimates reveals the mode of vaccine action.

Let unvaccinated individuals be infected at constant hazard $\lambda>0$. A leaky vaccine multiplies every vaccinee's hazard by $\theta\in(0,1)$; an all-or-nothing vaccine fully protects a fraction $\alpha\in(0,1)$ of vaccinees and leaves the rest unprotected. For $t>0$ define $\mathrm{VE}_{CI}(t)=1-\mathrm{CI}_v(t)/\mathrm{CI}_u(t)$ from cumulative incidences and $\mathrm{VE}_{HR}(t)=1-h_v(t)/h_u(t)$ from hazards.

**Theorem (Halloran, Haber and Longini, 1992).** Under the hypotheses above, for the leaky vaccine $\mathrm{VE}_{HR}(t)=1-\theta$ for all $t$, while for the all-or-nothing vaccine $\mathrm{VE}_{CI}(t)=\alpha$ for all $t$, and

$$
\mathrm{VE}_{CI}^{\mathrm{leaky}}(t)=1-\frac{1-e^{-\theta\lambda t}}{1-e^{-\lambda t}},\qquad \mathrm{VE}_{HR}^{\mathrm{AoN}}(t)=1-\frac{(1-\alpha)e^{-\lambda t}}{(1-\alpha)e^{-\lambda t}+\alpha},
$$

the first decreasing from $1-\theta$ to $0$ as $t$ goes from $0$ to $\infty$ and the second increasing from $\alpha$ to $1$; with heterogeneous (frailty-distributed) hazards the hazard-based estimates acquire further time dependence.

## Depends on

None.

## Proof depends on

- [Herd immunity threshold under gamma-distributed susceptibility or connectivity](../../sir-seir-and-sis-models/seir-epidemic-model/heterogeneous-susceptibility-herd-immunity-threshold.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Leaky and all-or-nothing vaccine models under constant force of infection.
2. Closed-form cumulative incidences and hazards in each arm.
3. Monotonicity of efficacy measures in time and effects of frailty heterogeneity.

## Sources

- [M. E. Halloran, M. Haber and I. M. Longini Jr., *Interpretation and Estimation of Vaccine Efficacy under Heterogeneity*, American Journal of Epidemiology 136 (1992), 328-343](https://doi.org/10.1093/oxfordjournals.aje.a116498)
