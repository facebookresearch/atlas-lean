# Hypoexponential mosquito egg-to-emergence time

This page concerns development time in a stage-structured *Anopheles* model whose aquatic phase is split into early instars, late instars and pupae. It asks what probability law the time from egg to adult emergence has in this model.

**Setting.** The aquatic phase is split into three compartments: early larval instars (eggs and instars 1–2), late larval instars (instars 3–4) and pupae. These stages have mean durations $d_E, d_L, d_P > 0$. Pupae die at a constant rate $\mu_P > 0$. Early and late instars die at rates $\mu_E$ and $\mu_L$, which depend on the current numbers of early and late instars and are taken at their current values. The model is a system of ordinary differential equations with constant per-capita rates of progression between stages, so an individual leaves stage $X$ at the constant rate $1/d_X + \mu_X$, and the time it spends in that stage is exponentially distributed. A probability law is hypoexponential when it is the law of a sum of independent exponential random variables, whose rates can differ.

**Proposition.** The time spent from egg to emergence is a sum of three independent exponential durations, so its law is hypoexponential (approximately gamma-shaped), not exponential.

## Depends on

None.

## Proof depends on

None.

## Expansion

This is the motivation for splitting the aquatic phase: a single compartment would allow implausibly short development times.

## Sources

- M. T. White, J. T. Griffin, T. S. Churcher, N. M. Ferguson, M.-G. Basáñez, A. C. Ghani, "Modelling the impact of vector control interventions on *Anopheles gambiae* population dynamics", Parasites & Vectors 4 (2011) 153, Methods, "Mosquito population dynamics" (paragraph after Eq. (1)), <https://doi.org/10.1186/1756-3305-4-153> (PMC3158753).
