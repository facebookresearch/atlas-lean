# An ambient neighborhood for a local analytic variety

Let $X$ be a subset of an open set $U\subseteq\mathbb C^n$. Suppose that each $x\in X$ has an open neighborhood in $U$ on which $X$ is the common zero set of a family of holomorphic functions. Then there is an open neighborhood $V$ of $X$ in $U$ such that $X$ is an analytic subvariety of $V$: local equations for $X$ exist near every point of $V$, not just at points of $X$. The set $X$ need not be closed in $U$.

For example, the coordinate disc $X=\{(0,w):|w|<1\}$ is an analytic subvariety of the open Euclidean unit ball in $\mathbb C^2$, but is not an analytic subvariety of $\mathbb C^2$.

## Depends on

- [Zero Set](../analytic-nullstellensatz/zero-set.md): on a neighborhood the equations mean simultaneous vanishing of their representatives. The family may depend on the neighborhood; no global defining family is required.
- [Analytic On Nhd iff differentiable On of finite Dimensional](../holomorphic-functions-of-several-variables-are-a/analytic-on-nhd-iff-differentiable-on-of.md): the local equations are holomorphic throughout their respective open sets.
- [Closed set](../../../../Topology/topological-spaces/open-and-closed-sets/closed-set.md): closedness is relative to the chosen ambient open set.
- [Unit ball of ℂ²](../long-and-fatou-bieberbach-domains/unit-ball.md): the ball in the example is $|z|^2+|w|^2<1$.

## Proof depends on

- [Topological space](../../../../Topology/topological-spaces/topological-space.md): take $V$ to be the union of the open defining neighborhoods of all points in $X$. Every point of this union lies in one such neighborhood, where the equations already define $X$.
- [A map between topological spaces is continuous if and only if preimages of closed sets are closed](../../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md): holomorphic equations have relatively closed zero sets; their intersection is closed on each defining neighborhood, so the complement of a subvariety is open in its ambient set. The coordinate disc omits its limit point $(0,1)$ in $\mathbb C^2$.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): inside the ball the one equation $z=0$ cuts out the disc. The projection $(z,w)\mapsto z$ is its own complex-linear derivative, with identically zero remainder.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=183), v4.5 (December 9, 2026), §6.5, unnumbered paragraph immediately after Example 6.5.3, printed p. 183 (ambient-neighborhood assertion and coordinate-disc example); [Definition 6.5.1, p. 182](https://www.jirka.org/scv/scv.pdf#page=182) (ambient-point condition). The union-of-neighborhoods and closure arguments are independent verifications.
