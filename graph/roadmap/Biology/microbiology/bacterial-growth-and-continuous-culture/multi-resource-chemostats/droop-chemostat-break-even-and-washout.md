# Break-even quota and washout in the Droop chemostat

In the single-species Droop cell-quota chemostat, positive persistence requires both $D < \mu'_\infty$ and inlet uptake $\rho(S_{\mathrm{in}}) > D Q^*$ at the break-even quota $Q^* = \mu'_\infty Q_{\min} / (\mu'_\infty - D)$; otherwise biomass washes out globally, whereas above threshold a unique positive steady state exists and attracts all positive trajectories.

**Setting.** Consider the Droop chemostat $\dot{S} = D(S_{\mathrm{in}} - S) - \rho(S) X$, $\dot{Q} = \rho(S) - \mu(Q) Q$, $\dot{X} = (\mu(Q) - D) X$ with $D, S_{\mathrm{in}}, Q_{\min}, \mu'_\infty, \rho_{\max}, K_\rho > 0$, $\mu(Q) = \mu'_\infty(1 - Q_{\min} / Q)$, and $\rho(S) = \rho_{\max} S / (K_\rho + S)$ on the invariant domain $S \ge 0$, $Q \ge Q_{\min}$, $X \ge 0$.

**Theorem (Droop chemostat threshold and equilibrium).**

1. **Equilibrium quota and break-even substrate:** Whenever $D < \mu'_\infty$, $\mu(Q) = D$ has the unique solution

$$Q^* = \frac{\mu'_\infty\, Q_{\min}}{\mu'_\infty - D} > Q_{\min},$$

and if in addition $D Q^* < \rho(S_{\mathrm{in}})$, the uptake balance $\rho(S^*) = D Q^*$ has the unique solution

$$S^* = \frac{K_\rho\, D Q^*}{\rho_{\max} - D Q^*} \in (0, S_{\mathrm{in}}), \qquad X^* = \frac{S_{\mathrm{in}} - S^*}{Q^*} > 0.$$

2. **Washout dichotomy:** If either $D \ge \mu'_\infty$, or ($D < \mu'_\infty$ and $D Q^* \ge \rho(S_{\mathrm{in}})$), then no positive equilibrium exists and every trajectory with $X(0) \ge 0$, $S(0) \ge 0$, $Q(0) \ge Q_{\min}$ washes out: $X(t) \to 0$ and $S(t) \to S_{\mathrm{in}}$ as $t \to \infty$.
3. **Persistence above threshold:** If $D < \mu'_\infty$ and $D Q^* < \rho(S_{\mathrm{in}})$, then $(S^*, Q^*, X^*)$ is the unique positive equilibrium and attracts every trajectory with $X(0) > 0$, $S(0) \ge 0$, $Q(0) \ge Q_{\min}$.

## Depends on

- [Droop cell-quota model of variable-yield microbial growth](../microbial-growth/droop-cell-quota-growth-model.md)
- [Global dynamics of the single-species chemostat](../../../population-dynamics/species-interactions-and-chemostats/chemostat/global-dynamics-of-the-single-species-chemostat.md)

## Proof depends on

- [Droop cell-quota model of variable-yield microbial growth](../microbial-growth/droop-cell-quota-growth-model.md)

## Sources

- H. L. Smith and P. Waltman, *The Theory of the Chemostat: Dynamics of Microbial Competition*, Cambridge University Press (1995), Ch. 8 (Variable-Yield Models, pp. 182–207, single-population Droop chemostat washout and global attraction). <https://doi.org/10.1017/cbo9780511530043>
- M. R. Droop, "Vitamin B12 and Marine Ecology. IV. The Kinetics of Uptake, Growth and Inhibition in *Monochrysis lutheri*", *Journal of the Marine Biological Association of the United Kingdom* 48(3) (1968), 689–733. <https://doi.org/10.1017/S0025315400019238>
