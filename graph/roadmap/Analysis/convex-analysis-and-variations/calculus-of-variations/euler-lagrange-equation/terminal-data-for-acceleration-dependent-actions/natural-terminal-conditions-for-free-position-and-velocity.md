# Natural terminal conditions for free position and velocity

Consider a stationary smooth curve for the scalar acceleration action, with fixed terminal time $t_1$. At the right endpoint the necessary conditions depend on which values of the curve are prescribed:

- If both $q(t_1)$ and $q'(t_1)$ are prescribed, their variations vanish, so the right endpoint gives no additional condition.
- If $q(t_1)$ alone is prescribed, the free terminal velocity requires $L_a+M_v=0$ at $t_1$.
- If both terminal position and terminal velocity are free, then at $t_1$ one must have both $L_a+M_v=0$ and $L_v-\frac{d}{dt}L_a+M_z=0$.

Stationarity means that the first variation vanishes for every smooth direction respecting the prescribed data. The endpoint conditions above use variations supported away from the left endpoint, or with value and first derivative zero there, so no left-end contribution enters. All derivatives of $M$ use the terminal pair; derivatives of $L$ use the curve, including its acceleration.

## Depends on

- [Scalar acceleration action with terminal cost](scalar-acceleration-action-with-terminal-cost.md)
- [Partial derivative on Euclidean coordinate space](../../../../../Probability/stochastic-calculus/fokker-planck-equation/pderiv.md)

## Proof depends on

- [Interior equation for an acceleration-dependent action](interior-equation-for-an-acceleration-dependent-action.md)
- [Terminal contribution to the first variation](terminal-contribution-to-the-first-variation.md)
- [Error of Hermite interpolation](../../../../numerical-analysis/quadrature-interpolation-and-differentiation/polynomial-and-spline-interpolation/hermite-interpolation-error.md): the two-endpoint interpolation polynomials give independent right-end values and derivatives while the left-end pair is zero; only the interpolation formula is needed.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=316), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §10.2.5, (10.2.18)–(10.2.21) and the three discussions of fixed or free terminal data, p. 306.
