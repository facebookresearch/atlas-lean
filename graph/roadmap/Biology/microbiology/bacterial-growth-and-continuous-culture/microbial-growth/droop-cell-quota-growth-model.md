# Droop cell-quota model of variable-yield microbial growth

The Droop model decouples nutrient uptake from immediate biomass growth by tracking internal cellular nutrient quota $Q \ge Q_{\min} > 0$, setting the specific growth rate to $\mu(Q) = \mu'_\infty (1 - Q_{\min} / Q)$ and embedding uptake and dilution into a three-variable chemostat system.

**Definition.** Fix positive parameters: theoretical infinite-quota growth rate $\mu'_\infty > 0$, subsistence (minimum) cell quota $Q_{\min} > 0$, maximal nutrient uptake rate $\rho_{\max} > 0$, uptake half-saturation constant $K_\rho > 0$, chemostat dilution rate $D > 0$, and inlet nutrient concentration $S_{\mathrm{in}} > 0$.

1. **Droop specific growth rate and uptake rate:** For internal quota $Q \ge Q_{\min}$ and external limiting nutrient $S \ge 0$,

$$\mu(Q) = \mu'_\infty \left(1 - \frac{Q_{\min}}{Q}\right) \ge 0, \qquad \rho(S) = \frac{\rho_{\max}\, S}{K_\rho + S} \ge 0.$$

2. **Droop chemostat ODE system:** For external substrate $S(t) \ge 0$, internal cell quota $Q(t) \ge Q_{\min}$, and biomass $X(t) \ge 0$,

$$\dot{S} = D(S_{\mathrm{in}} - S) - \rho(S)\, X, \qquad \dot{Q} = \rho(S) - \mu(Q)\, Q, \qquad \dot{X} = \bigl(\mu(Q) - D\bigr)\, X.$$

Total nutrient per unit volume $T(t) = S(t) + Q(t) X(t)$ obeys $\dot{T} = D(S_{\mathrm{in}} - T)$, relaxing exponentially to the inlet concentration $S_{\mathrm{in}}$.

## Depends on

- [Monod growth kinetics and batch-culture yield model](monod-growth-and-yield-model.md)
- [The chemostat vector field](../../../population-dynamics/species-interactions-and-chemostats/chemostat/vector-field.md)

## Proof depends on

None.

## Sources

- M. R. Droop, "Vitamin B12 and Marine Ecology. IV. The Kinetics of Uptake, Growth and Inhibition in *Monochrysis lutheri*", *Journal of the Marine Biological Association of the United Kingdom* 48(3) (1968), 689–733, Sec. "Cell Quota". <https://doi.org/10.1017/S0025315400019238>
- H. L. Smith and P. Waltman, *The Theory of the Chemostat: Dynamics of Microbial Competition*, Cambridge University Press (1995), Ch. 8 (Variable-Yield Models, pp. 182–207). <https://doi.org/10.1017/cbo9780511530043>
