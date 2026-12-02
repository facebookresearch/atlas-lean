# Existence, uniqueness and efficiency of equilibrium in the Rossi-Hansberg–Wright model

In the [Rossi-Hansberg–Wright urban growth model](urban-growth-model.md), with $0 < \gamma_j + \epsilon_j < 1/2$ for every industry $j$: there is exactly one symmetric Pareto-efficient allocation, the solution of the planner's problem of maximizing $(1-\delta)\mathbb E_0\bigl[\sum_t\delta^tN_t\sum_j\ln(C_{tj}/N_t)\bigr]$ subject to the industry resource constraints, the population constraint $N_t = \sum_jN_{tj}$ and the accumulation laws for physical and human capital; and there is exactly one symmetric competitive equilibrium (with property developers), which coincides with that allocation.

## Depends on

- [Rossi-Hansberg–Wright urban growth model](urban-growth-model.md)
- [Aggregate constant returns to scale in the Rossi-Hansberg–Wright model](aggregate-constant-returns-to-scale.md)

## Expansion

This page becomes ready once:

- the planner's problem with the optimal number of cities substituted, a concave log-linear stochastic dynamic program, is stated as its own page, together with the existence and uniqueness of its solution and the closed-form value function $V = D_0 + \sum_j[D_{Hj}\ln H_{tj} + D_{Kj}\ln K_{tj} + D_{Aj}\ln A_{tj}]$ (statement prerequisite and proof obligation; the source's Appendix A.1 solves it by guess and verify);
- the developers' problem and the equilibrium conditions are stated, and their first-order conditions are matched with the planner's (proof obligation; Appendix A.2, proof of Proposition 1).

## Sources

- E. Rossi-Hansberg and M. L. J. Wright, "Urban structure and growth", *Review of Economic Studies* 74(2):597–624, 2007, <https://doi.org/10.1111/j.1467-937X.2007.00432.x>: Section 2.5 (equilibrium), Section 2.6 (efficient allocations, the planner's problem (5)–(9) and Proposition 1), Section 3.1 (where the condition $\gamma_j + \epsilon_j < 1/2$ is imposed for the choice of the number of cities), Appendix A.1 (solution of the planner's problem) and Appendix A.2 (proof of Proposition 1). (Read in the published version.)
