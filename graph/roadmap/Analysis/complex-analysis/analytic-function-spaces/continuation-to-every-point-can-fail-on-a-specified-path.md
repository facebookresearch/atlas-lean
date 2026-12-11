# Continuation to every point can fail on a specified path

Let $s$ be the holomorphic square-root germ at $1$ with $s(1)=1$. The germ

$$f(z)=\frac{1}{1+s(z)}$$

can be analytically continued from $1$ to each point of $\mathbb C\setminus\{0\}$ along some path in that set. It cannot, however, be analytically continued along the whole loop $\gamma(t)=e^{2\pi i t}$, $0\le t\le1$. The square root itself continues around this loop and returns with value $-1$, so the reciprocal has no holomorphic endpoint germ there. Thus existence of a path for each endpoint does not give continuation along every path.

## Depends on

- [Holomorphic Germs At](../several-complex-variables/rings-of-convergent-power-series/holomorphic-germs-at.md): take one complex variable and the center $1$; a square-root germ satisfies $s(z)^2=z$ near that center.
- [Path in a topological space](../../../Topology/algebraic-topology/homotopy-theory/paths-and-path-homotopies/path-topological-space.md): continuation along a path assigns holomorphic functions on discs about its points, agreeing on overlaps for nearby parameter values, starting with the specified germ.
- [Is Piecewise C1 circle Path](../cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/is-piecewise-c1-circle-path.md): the chosen loop runs counterclockwise once around the origin, starting and ending at $1$.

## Proof depends on

- [The derivative of the inverse of an injective holomorphic map](../geometric-function-theory/injective-holomorphic-maps/has-deriv-at-inv-fun-on.md): squaring is injective on a sufficiently small disc around each nonzero root, and its local inverse is a holomorphic branch.
- [Identity theorem for holomorphic maps between one-dimensional complex manifolds](../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/eq-of-frequently-eq.md): agreement of neighboring function elements determines the continued values along a fixed path, so the terminal square-root sign cannot be chosen anew.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=226), v1.10 (November 5, 2026), §10.2, Definition 10.2.5 and Example 10.2.6, printed p. 226; [Definition 10.2.1 and Proposition 10.2.2, p. 224](https://www.jirka.org/ca/ca.pdf#page=224), for continuation along a path and uniqueness of its values.
- Pinned Mathlib: [positive powers give coverings away from zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/CoveringMap.lean#L69-L80). This applies to the square root sheets, not to the reciprocal on a sheet where its denominator vanishes.
