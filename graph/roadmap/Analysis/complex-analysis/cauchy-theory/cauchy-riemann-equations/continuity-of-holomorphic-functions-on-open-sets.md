# Holomorphic functions are continuous

Let $U\subseteq\mathbb C$ be [open](../../../../Topology/topological-spaces/topological-space.md) and $f:U\to\mathbb C$ be [holomorphic](holomorphic-function.md). Then $f$ is [continuous](../../../../Topology/topological-spaces/continuous-map.md).

## Depends on

- [Holomorphic function](holomorphic-function.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Subspace topology](../../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md): continuity is on the given open set.

## Proof depends on

- Openness gives $U$ as a neighborhood of each $z\in U$. For any extension $F:\mathbb C\to\mathbb C$ of $f$, `HasDerivWithinAt.hasDerivAt` converts the derivative within $U$ at $z$ to the ambient derivative.
- [Derivative as a limit of increment quotients](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-by-a-limit-of-increment-quotients.md): the limit (2.1) gives a derivative at each point of the open set.
- [A function with a derivative at a point is continuous there](../../../calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md): the pointwise form for complex derivatives.
- `continuousOn_of_forall_continuousAt`: pointwise ambient continuity of $F$ at every point of $U$ gives continuity on $U$.
- `continuousOn_iff_continuous_domRestrict`: continuity of $F$ on $U$ is equivalent to continuity of its restriction $f$ for the subspace topology.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis: Working the Complex Field*](https://www.jirka.org/ca/ca.pdf#page=27), version 1.10 (November 5, 2026), §2.1, Definition 2.1.1 and (2.1) (complex derivative and holomorphy), Proposition 2.1.3 (continuity) and Exercise 2.1.1 (direct proof left to the reader), p. 27.
- Mathlib: [increment quotient](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Slope.lean#L82-L85) and [continuity at a point with a derivative](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L888-L889).
- Mathlib: [`HasDerivWithinAt.hasDerivAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Basic.lean#L411-L413), [`continuousOn_of_forall_continuousAt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousOn.lean#L356-L357) and [`continuousOn_iff_continuous_domRestrict`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/ContinuousOn.lean#L110-L116).
