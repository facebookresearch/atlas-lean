# Initial and wall data for separated characteristics

For $t>0$ and $x>\mu t$, consider the separated equations $V_{j,t}+\lambda_j V_{j,x}+\alpha_j V_j=f_j$ with real constant $\lambda_j,\alpha_j$, known forcing continuous up to the initial line and wall, and initial data $V(x,0)=G(x)$ for $x>0$ extending continuously to $x=0$. Assume $\mu\ne\lambda_j$ for every $j$. A component with $\lambda_j<\mu$ is defined by the variation-of-constants formula from its initial data and forcing everywhere, including its trace at $x=\mu t$. If $\lambda_j>\mu$, its initial-data construction reaches only $x\ge\lambda_jt$; in $\mu t<x<\lambda_jt$ the backward characteristic meets the wall first. The equality $x=\lambda_jt$ is the characteristic from the corner. On that ray the initial-side construction uses the limiting value $G_j(0)$; no boundary compatibility is presumed here.

## Depends on

- [Components of a separated hyperbolic system](components-of-a-separated-hyperbolic-system.md)
- [Space-time point](../../scalar-conservation-laws-and-entropy-solutions/spacetime-point.md): write space and time as $(x,t)$ here; the linked convention places $t$ first.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Chain rule for Jacobian matrices](../../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): at time $s$ the spatial coordinate on the backward line is $x-\lambda_j(t-s)$. Its displacement from the wall is $x-\lambda_jt+(\lambda_j-\mu)s$, so its sign at $s=0$ distinguishes an initial foot from a wall foot.
- [Variation of constants on a compact interval](../../../../ordinary-differential-equations/variation-of-constants-on-a-compact-interval.md): starting at the first point on the initial line or wall, evolve its scalar value along the segment with coefficient $-\alpha_j$ and the given forcing on that segment. This characteristic construction does not require spatial differentiability of $G$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=105), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.8.3, Proposition 2.8.1, pp. 94–95, and §2.8.4, (2.8.4) and the following classification, p. 95; scalar separated equations (2.8.3), p. 94. Proposition 2.8.1 is stated for $B=0$; §2.8.4 explicitly returns to the separated equations (2.8.3), which include the diagonal zeroth-order term.
