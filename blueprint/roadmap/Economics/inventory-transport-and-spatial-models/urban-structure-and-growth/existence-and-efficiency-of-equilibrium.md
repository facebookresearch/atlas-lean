# Existence and uniqueness of the efficient allocation in the Rossi-Hansberg–Wright model

In the [Rossi-Hansberg–Wright urban growth model](urban-growth-model.md), suppose $0 < \gamma_j + \epsilon_j < 1/2$ for every industry $j$. Consider the *social planning problem*: choose state-contingent sequences $\{C_{tj}, X_{tj}, N_{tj}, \mu_{tj}, u_{tj}, K_{tj}, H_{tj}\}$, for dates $t = 0, 1, \dots$ and industries $j = 1, \dots, J$, with $\mu_{tj} > 0$ identical specialized cities in industry $j$, to maximize $(1 - \delta)\,\mathbb E_0\bigl[\sum_{t=0}^{\infty}\delta^tN_t\sum_{j=1}^{J}\ln(C_{tj}/N_t)\bigr]$ subject to, for all $t$ and $j$,

$$C_{tj} + X_{tj} + b\,\mu_{tj}\Bigl(\frac{N_{tj}}{\mu_{tj}}\Bigr)^{3/2} \le A_{tj}\,\mu_{tj}\Bigl(\frac{K_{tj}}{\mu_{tj}}\Bigr)^{\beta_j}\Bigl(\frac{H_{tj}}{\mu_{tj}}\Bigr)^{\alpha_j+\gamma_j}\Bigl(\frac{N_{tj}}{\mu_{tj}}\Bigr)^{1-\alpha_j-\beta_j+\epsilon_j}u_{tj}^{1-\alpha_j-\beta_j},$$

$N_t = \sum_jN_{tj}$, $K_{t+1j} = K_{tj}^{\omega_j}X_{tj}^{1-\omega_j}$ and $H_{t+1j} = H_{tj}[B_{0j} + (1 - u_{tj})B_{1j}]$, given $K_{0j}, H_{0j} > 0$. Then this problem has exactly one solution: there is exactly one symmetric Pareto-efficient allocation. This page states the part of the source's Proposition 1 about the efficient allocation; its part about the competitive equilibrium is not stated here.

## Depends on

- [Rossi-Hansberg–Wright urban growth model](urban-growth-model.md)

## Expansion

This page becomes ready once the planning problem with the optimal number of cities substituted, by [aggregate constant returns to scale](aggregate-constant-returns-to-scale.md), is shown to be a concave dynamic program whose solution exists and is unique (proof obligation; the source solves it in Appendix A.1).

## Sources

- E. Rossi-Hansberg and M. L. J. Wright, "Urban structure and growth", *Review of Economic Studies* 74(2):597–624, 2007, <https://doi.org/10.1111/j.1467-937X.2007.00432.x>: Section 2.5 (equilibrium), Section 2.6 (efficient allocations, the planner's problem (5)–(9) and Proposition 1), Section 3.1 (where the condition $\gamma_j + \epsilon_j < 1/2$ is imposed for the choice of the number of cities), Appendix A.1 (solution of the planner's problem). The page states the part of Proposition 1 about the efficient allocation; its part about the competitive equilibrium is not stated here. (Read in the published version.)
