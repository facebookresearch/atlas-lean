# Initial and wall data for separated characteristics

For $t>0$ and $x>\mu t$, consider the separated equations $V_{j,t}+\lambda_j V_{j,x}+\alpha_j V_j=f_j$ with continuous known forcing, real constant speeds and continuous initial data $V(x,0)=G(x)$ for $x\ge0$. Assume $\mu\ne\lambda_j$ for every $j$. A component with $\lambda_j<\mu$ is determined by its initial data and forcing everywhere, including its trace at $x=\mu t$. If $\lambda_j>\mu$, its initial-data construction reaches only $x\ge\lambda_jt$; in $\mu t<x<\lambda_jt$ the backward characteristic meets the wall first. The equality $x=\lambda_jt$ is the characteristic from the corner.

## Depends on

- [Components of a separated hyperbolic system](components-of-a-separated-hyperbolic-system.md)
- [Space-time point](../../scalar-conservation-laws-and-entropy-solutions/spacetime-point.md): write space and time as $(x,t)$ here; the linked convention places $t$ first.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): backtracking from $(x,t)$ gives spatial coordinate $x-\lambda_j(t-s)$ at time $s$.
- [Duhamel's formula (variation of constants)](../../../../ordinary-differential-equations/duhamel-variation-of-constants.md): on each such segment use the scalar forced ODE with coefficient $-\alpha_j$ and initial or boundary value at its first point.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=105), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.8.3, Proposition 2.8.1, pp. 94–95, and §2.8.4, (2.8.4) and the following classification, p. 95; scalar separated equations (2.8.3), p. 94.
