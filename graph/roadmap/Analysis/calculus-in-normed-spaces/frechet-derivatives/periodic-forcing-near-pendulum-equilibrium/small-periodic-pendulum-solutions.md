# Small periodic solutions of the forced pendulum

Let $T>0$ not be an integer multiple of $2\pi$. There is a neighborhood $U$ of the zero angle in $X_T$ and an $\varepsilon>0$ such that for every continuous real $T$-periodic forcing $h$ with $\|h\|_\infty<\varepsilon$, the equation

$$
u''(t)+\sin(u(t))=h(t)
$$

has exactly one solution in $U$. Here $U$ is a neighborhood for the periodic $C^2$ norm; uniqueness is local to the equilibrium $u=0$.

## Depends on

- [Periodic pendulum forcing map](periodic-pendulum-forcing-map.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): a neighborhood of zero contains an open ball about zero in the indicated norm.

## Proof depends on

- [Derivative of the pendulum forcing map at rest](linearization-at-rest-of-the-periodic-pendulum.md)
- [Resonant periods of the linearized pendulum](resonant-periods-of-the-linearized-pendulum.md)
- [Inverse function theorem on Banach manifolds, bijective form](../../../../Geometry/differential-geometry/differentiable-manifolds/diffeomorphisms-and-local-diffeomorphisms/of-bijective-mfderiv.md): use the real periodic Banach spaces as their own model manifolds, with the $C^1$ forcing map and its invertible derivative at zero.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=21), World Scientific, §13.4, Example 13.21, pp. 397–398, its small-forcing conclusion for (13.31), with the local inverse neighborhoods of Theorem 13.16, p. 393.

## Related topics

- [Inverse function theorem](../../inverse-function-theorem.md): this page treats finite-dimensional Euclidean spaces, not the periodic Banach spaces in the statement.
