# Mosquito aquatic-stage survival probabilities

This page concerns the aquatic stages of a stage-structured *Anopheles* model in which crowding raises larval death rates. It asks how likely an individual is to survive each aquatic stage at given larval densities, and how this likelihood changes with crowding.

**Setting.** Let $E$, $L \ge 0$ be the numbers of early larval instars (eggs and instars 1–2) and late larval instars (instars 3–4) in one breeding site at a given time. The total larval density is $E + L$. The early-instar, late-instar and pupal stages have mean durations $d_E, d_L, d_P > 0$, so an individual leaves stage $X$ by development at rate $1/d_X$. Pupae die at a constant rate $\mu_P > 0$. Crowding acts only on the feeding larval stages, linearly in total larval density, through the death rates

$$\mu_E(E,L) = \mu_E^0\left(1 + \frac{E + L}{K}\right), \qquad \mu_L(E,L) = \mu_L^0\left(1 + \gamma\,\frac{E + L}{K}\right),$$

with low-density rates $\mu_E^0, \mu_L^0 > 0$, carrying capacity $K > 0$ (rainfall-dependent in the source) and $\gamma > 0$ the relative strength of density dependence on late instars. Write $s_E$, $s_L$ and $s_P$ for the probabilities that an individual entering, respectively, the early-instar stage, the late-instar stage and the pupal stage survives that stage, that is, develops to the next stage before it dies, with the death rates held at their values at the current larval densities $E$ and $L$.

**Proposition.** Conditional on larval densities, the probabilities of surviving each aquatic stage are
$$s_E = \frac{1}{1 + d_E\,\mu_E(E,L)}, \qquad s_L = \frac{1}{1 + d_L\,\mu_L(E,L)}, \qquad s_P = \frac{1}{1 + d_P\,\mu_P},$$
each decreasing in total larval density (for $s_E, s_L$).

## Depends on

None.

## Proof depends on

None.

## Expansion

An individual in stage $X$ leaves by development at rate $1/d_X$ or by death at rate $\mu_X$, so it develops with probability $(1/d_X)/(1/d_X + \mu_X)$.

## Sources

- M. T. White, J. T. Griffin, T. S. Churcher, N. M. Ferguson, M.-G. Basáñez, A. C. Ghani, "Modelling the impact of vector control interventions on *Anopheles gambiae* population dynamics", Parasites & Vectors 4 (2011) 153, Methods, "Oviposition" (Eqs. (4) and (6)) and "Density-dependent larval mortality" (Eq. (7)), <https://doi.org/10.1186/1756-3305-4-153> (PMC3158753).
