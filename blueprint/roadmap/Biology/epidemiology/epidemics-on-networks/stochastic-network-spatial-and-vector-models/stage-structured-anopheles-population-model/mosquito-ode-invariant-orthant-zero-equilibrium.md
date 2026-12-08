# Mosquito ODE: invariant orthant, zero equilibrium

This page concerns the stage-structured ODE model of an *Anopheles* population in one breeding site, where crowding acts on larval death rates. It asks whether the model keeps all stage numbers non-negative, and whether the empty population is a steady state.

**Setting.** Let $E(t)$, $L(t)$, $P(t)$, $M(t) \ge 0$ be the numbers of early larval instars (eggs and instars 1–2), late larval instars (instars 3–4), pupae and adult females in one breeding site. Adult females lay $\beta$ eggs per day ([oviposition rate](oviposition-rate-from-the-gonotrophic-cycle.md)). The stages have mean durations $d_E, d_L, d_P > 0$. Pupae and adults die at constant rates $\mu_P, \mu_M > 0$, and half of emerging adults are female. Crowding acts only on the feeding larval stages, linearly in total larval density, through the death rates

$$\mu_E(E,L) = \mu_E^0\left(1 + \frac{E + L}{K}\right), \qquad \mu_L(E,L) = \mu_L^0\left(1 + \gamma\,\frac{E + L}{K}\right),$$

with low-density rates $\mu_E^0, \mu_L^0 > 0$, carrying capacity $K > 0$ (rainfall-dependent in the source) and $\gamma > 0$ the relative strength of density dependence on late instars. The dynamics are

$$
\begin{aligned}
\frac{dE}{dt} &= \beta M - \frac{E}{d_E} - \mu_E(E,L)\,E, &
\frac{dL}{dt} &= \frac{E}{d_E} - \frac{L}{d_L} - \mu_L(E,L)\,L, \\
\frac{dP}{dt} &= \frac{L}{d_L} - \frac{P}{d_P} - \mu_P P, &
\frac{dM}{dt} &= \frac{P}{2 d_P} - \mu_M M .
\end{aligned}
$$

A set is forward invariant when every solution that starts in it stays in it for all later times. Here $0$ is the state $E = L = P = M = 0$.

**Proposition.** The closed orthant $\{E, L, P, M \ge 0\}$ is forward invariant, and $0$ is an equilibrium.

## Depends on

- [Oviposition rate from the gonotrophic cycle](oviposition-rate-from-the-gonotrophic-cycle.md)

## Proof depends on

None.

## Expansion

Each right-hand side is non-negative when its own variable is zero and the others are non-negative.

## Sources

- M. T. White, J. T. Griffin, T. S. Churcher, N. M. Ferguson, M.-G. Basáñez, A. C. Ghani, "Modelling the impact of vector control interventions on *Anopheles gambiae* population dynamics", Parasites & Vectors 4 (2011) 153, Methods, "Mosquito population dynamics" (Eq. (1)) and "Density-dependent larval mortality" (Eq. (7)), <https://doi.org/10.1186/1756-3305-4-153> (PMC3158753).
