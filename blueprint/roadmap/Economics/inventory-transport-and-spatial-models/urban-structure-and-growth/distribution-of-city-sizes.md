# The distribution of city sizes in the Rossi-Hansberg–Wright model

In the [Rossi-Hansberg–Wright urban growth model](urban-growth-model.md), in the efficient equilibrium, the log growth rate of a city of industry $j$, $\ln(N_{t+1j}/\mu_{t+1j}) - \ln(N_{tj}/\mu_{tj})$, is given by the source's equation (14) in terms of the productivity shocks $A_{tj}$, the exponents $\hat\alpha_j$, $\hat\beta_j$ of [aggregate constant returns](aggregate-constant-returns-to-scale.md) and the capital-accumulation parameter $\omega_j$. This node covers the source's three results on the resulting city sizes:

1. **Gibrat's and Zipf's laws (Proposition 3).** The growth process of city sizes is independent of city size (Gibrat's law) if and only if either there is no physical capital ($\hat\beta_j = 0$ or $\omega_j = 1$) and productivity shocks are permanent, or $\hat\alpha_j = 0$, $\hat\beta_j = 1$, $\omega_j = 0$ and shocks are temporary; and in that case, if city sizes are bounded below by $\underline s > 0$, the invariant distribution of city sizes converges to a Pareto distribution with coefficient $1$ (Zipf's law) as $\underline s \to 0$.
2. **Concavity (Proposition 4).** Outside these two cases, city growth rates revert to the mean, and if productivity levels are uniformly bounded there is exactly one invariant distribution of city sizes, with thinner tails than a Pareto distribution with coefficient $1$.
3. **Dispersion (Proposition 5).** Outside these two cases, the standard deviation of city sizes increases with the standard deviation of industry shocks.

## Depends on

- [Rossi-Hansberg–Wright urban growth model](urban-growth-model.md)
- [Aggregate constant returns to scale in the Rossi-Hansberg–Wright model](aggregate-constant-returns-to-scale.md)
- [Existence, uniqueness and efficiency of equilibrium in the Rossi-Hansberg–Wright model](existence-and-efficiency-of-equilibrium.md)

## Expansion

A good expansion splits this node into one page per result, each ready once:

- the city growth equation (14) is stated and derived from the planner's solution (statement prerequisite; the source's footnote 9 and Appendix A.1);
- the stochastic-process notions the results use are made precise as their own pages: Gibrat's law as independence of the conditional distribution of the growth rate from current size, the invariant distribution of city sizes with the lower bound $\underline s$ and the entry and exit of cities, reversion to the mean, and "thinner tails than Pareto with coefficient 1" (statement prerequisites);
- the Levy–Solomon and Malcai et al. results on multiplicative processes with a lower bound, which the proof of Proposition 3 uses, are stated as prerequisites with their own sources (proof obligation; Appendix A.2).

## Sources

- E. Rossi-Hansberg and M. L. J. Wright, "Urban structure and growth", *Review of Economic Studies* 74(2):597–624, 2007, <https://doi.org/10.1111/j.1467-937X.2007.00432.x>: Section 3.4 (equation (14) and Proposition 3), Section 3.5 (Propositions 4 and 5) and Appendix A.2 (their proofs). (Read in the published version.)
