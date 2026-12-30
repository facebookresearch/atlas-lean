# Average Lyapunov functions for semiflows on compact spaces

Let $(\varphi_t)_{t \ge 0}$ be a continuous semiflow on a compact metric space $X$, and let $P : X \to [0, \infty)$ and $\Psi : X \to \mathbb R$ be continuous with

$$
P(\varphi_t(x)) = P(x) \, \exp \int_0^t \Psi(\varphi_s(x)) \, ds \qquad (x \in X, \ t \ge 0) .
$$

Let $S = \{x \in X : P(x) = 0\}$. Then $S$ and $X \setminus S$ are forward invariant. Suppose that for every $x \in S$ there is a $T > 0$ with

$$
\int_0^T \Psi(\varphi_s(x)) \, ds > 0 .
$$

Then there is a compact set $K \subset X \setminus S$ such that for every $x \in X \setminus S$ the point $\varphi_t(x)$ is in $K$ for all sufficiently large $t$.

So $P$ does not have to increase near $S$ at every moment, but only on average along the orbits in $S$.

## Depends on

- [A jointly continuous time action](../../topological-symbolic-dynamics/actions-orbits-and-limit-sets/flows-on-topological-spaces/a-jointly-continuous-time-action.md), for semiflows, with the times $t\ge0$
- [Compact space](../../../Topology/topological-spaces/compact-space.md)

## Proof depends on

- [Average growth on a compact set extends to a neighbourhood](average-growth-extends-to-a-neighbourhood.md), for the set $S$, compact as a closed subset of $X$
- [Repeated average growth gives an eventual lower bound](repeated-average-growth-gives-a-lower-bound.md), for the compact set $K$
- [A closed subset of a compact space is compact](../../../Topology/compactness/closed-subset-compact.md)
- [A continuous function on a compact set attains its minimum](../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md) and [its maximum](../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)

## Expansion

The two steps of the proof have their own pages: the [average increase near $S$](average-growth-extends-to-a-neighbourhood.md) by compactness, and the [bound on the time](repeated-average-growth-gives-a-lower-bound.md) for which $P$ can be small. It remains to compare the statement with the cited theorem of Hutson.

## Related topics

- [Average Lyapunov function permanence criterion](../../../Biology/population-dynamics/lotka-volterra-predator-prey-model/competition-and-coexistence/permanence-and-coexistence/average-lyapunov-permanence-criterion.md): the criterion for Lotka–Volterra systems

## Sources

- V. Hutson, "A theorem on average Liapunov functions", *Monatshefte für Mathematik* 98(4) (1984), 267–275, Theorem 2.2, <https://doi.org/10.1007/bf01540776> (not read; unverified), for a theorem of this kind.

The form given here and its proof are derived here.
