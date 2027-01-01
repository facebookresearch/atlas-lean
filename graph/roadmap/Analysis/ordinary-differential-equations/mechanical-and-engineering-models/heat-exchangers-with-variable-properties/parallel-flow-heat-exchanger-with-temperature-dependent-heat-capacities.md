# Parallel-flow heat exchanger with temperature-dependent heat capacities

This node covers the steady parallel-flow exchanger with variable specific heats. Let $\dot m_h, \dot m_c, U, P, L > 0$ and let $c_h, c_c$
be positive Lipschitz functions of temperature. Consider on $[0, L]$

$$\dot m_h c_h(T_h)\,T_h' = -UP\,(T_h - T_c), \qquad \dot m_c c_c(T_c)\,T_c' = UP\,(T_h - T_c),$$

with $T_h(0) > T_c(0)$. There is exactly one solution on $[0, L]$; along it $T_h$ is strictly decreasing, $T_c$ strictly increasing, and
$T_h - T_c$ is positive and strictly decreasing. With $H_h' = \dot m_h c_h$ and $H_c' = \dot m_c c_c$, the energy balance
$H_h(T_h(0)) - H_h(T_h(L)) = H_c(T_c(L)) - H_c(T_c(0))$ holds, and the transferred heat is less than the smaller of the two streams' enthalpy
changes on cooling or heating to the other stream's inlet temperature.

## Depends on

- [A derivative vector at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md), for differentiation in position and temperature

## Proof depends on

- [Picard–Lindelöf theorem with an explicit existence interval](../../existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md), for local existence and uniqueness
- [Compact return criterion for extending an ODE solution](../../existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/compact-return-criterion-for-extending-an-ode-solution.md), to continue the solution using a compact temperature range
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md), to pass from derivative signs to strict inequalities
- [Enthalpy balance along a parallel-flow exchanger](enthalpy-balance-along-a-parallel-flow-exchanger.md), evaluated at $x=L$

## Expansion

For fixed inlet temperatures $T_h(0)=h_0>c_0=T_c(0)$, the remaining results are:

- Existence and uniqueness of continuously differentiable profiles on $[0,L]$, with one-sided derivatives at the endpoints.
- Positivity and strict decrease of the temperature gap, strict decrease of $T_h$ and strict increase of $T_c$.
- Strict upper bounds on the transferred heat at $L$ by both $H_h(h_0)-H_h(c_0)$ and $H_c(h_0)-H_c(c_0)$.

## Sources

- T. L. Bergman, A. S. Lavine, F. P. Incropera and D. P. DeWitt, *Fundamentals of Heat and Mass Transfer*, 7th edition, Wiley, 2011, for heat-exchanger analysis (not read; unverified).
