# Mortality dominance blocks global stabilization

This page asks whether the lumped chemostat with natural mortality can be globally stabilized at a given equilibrium by a nonnegative dilution feedback when, near the inlet substrate concentration, mortality exceeds the available growth and the growth rate decreases.

Consider the chemostat with mortality $\dot X = (p_0\mu(S) - b - D)X$, $\dot S = D(S_{\mathrm{in}}-S) - \mu(S)X$ on the open quadrant $(0,\infty)\times(0,S_{\mathrm{in}})$. Here $X$ is the biomass concentration, $S$ the limiting substrate concentration, $S_{\mathrm{in}} > 0$ the inlet substrate concentration, $D \ge 0$ the dilution rate (the control input), $p_0 > 0$ a yield coefficient and $b \ge 0$ the mortality rate. The specific growth rate $\mu : [0,\infty) \to [0,\infty)$ is a bounded $C^1$ function with $\mu(0) = 0$ and $\mu(S) > 0$ for $S > 0$, and $\mu'$ is its derivative. An equilibrium $(X^*, S^*)$ in the open quadrant obtained with constant dilution $D^* > 0$ satisfies $p_0\mu(S^*) = b + D^*$ and $X^* = D^*(S_{\mathrm{in}}-S^*)/\mu(S^*)$.

The logarithmic coordinates are $x_1 = \ln\big(\mu(S^*)X/(D^*(S_{\mathrm{in}}-S))\big)$ and $x_2 = \ln\big(S(S_{\mathrm{in}}-S^*)/(S^*(S_{\mathrm{in}}-S))\big)$. They map the open quadrant onto $\mathbb{R}^2$ and $(X^*, S^*)$ to $0$. A feedback $D(X,S)$ globally stabilizes $(X^*, S^*)$ when $(X^*, S^*)$ is a globally asymptotically stable equilibrium of the closed-loop system on the whole open quadrant.

**Theorem.** Suppose there is $\bar S \in (S^*, S_{\mathrm{in}})$ with $p_0\mu(S_{\mathrm{in}}) < p_0\mu(\bar S) < b$ and $\mu'(S) \le 0$ for all $S \in [\bar S, S_{\mathrm{in}}]$. Then no nonnegative locally Lipschitz feedback $D(X,S) \ge 0$ globally stabilizes $(X^*, S^*)$: for every such feedback the closed-loop system has unbounded solutions in the logarithmic coordinates, i.e. solutions that leave every compact subset of the open quadrant.

## Depends on

None.

## Proof depends on

None.

## Expansion

Heuristically, when the substrate is near $S_{\mathrm{in}}$, mortality exceeds the maximal net growth available on $[\bar S, S_{\mathrm{in}}]$, so the biomass decreases there whatever the dilution. Since dilution can only push $S$ toward $S_{\mathrm{in}}$ and consumption is weak at low biomass, initial conditions with small $X$ and $S$ close to $S_{\mathrm{in}}$ remain in this strip while $X \to 0$, which in logarithmic coordinates is an unbounded trajectory. The monotonicity condition on $\mu$ prevents escape toward smaller $S$ through faster consumption.

## Sources

- Iasson Karafyllis, Epiphane Loko, Miroslav Krstić, Antoine Chaillet, "Global stabilisation of chemostats with nonzero mortality and substrate dynamics", International Journal of Control 99 (2026), 3122–3142, <https://doi.org/10.1080/00207179.2026.2713102>. Published version of arXiv:2502.09310, cited next; locators there refer to the arXiv version.
- I. Karafyllis, E. Loko, M. Krstic, A. Chaillet, "Global Stabilization of Chemostats with Nonzero Mortality and Substrate Dynamics", arXiv:2502.09310 (2025), Section 2, Theorem 2. <https://doi.org/10.48550/arXiv.2502.09310>
