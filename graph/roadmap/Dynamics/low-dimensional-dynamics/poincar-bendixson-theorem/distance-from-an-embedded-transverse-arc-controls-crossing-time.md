# Distance from an embedded transverse arc controls crossing time

Let $I,J\subseteq\mathbb R$ be open intervals. Let $s:I\to\mathbb R^2$ be a homeomorphism onto its image $\Sigma=s(I)$ with the subspace topology, and let $u:J\to\mathbb R^2$ be a path. Suppose $s(r_0)=u(t_0)$ for $r_0\in I$ and $t_0\in J$. Assume that $s$ is differentiable at $r_0$ and $u$ at $t_0$, with

$$
s'_1(r_0)u'_2(t_0)-s'_2(r_0)u'_1(t_0)\ne 0.
$$

There exist $c>0$ and $\delta>0$ such that for every $t\in J$ with $|t-t_0|<\delta$, the Euclidean distance to the entire image satisfies

$$
\operatorname{dist}(u(t),\Sigma)
=\inf_{r\in I}\|u(t)-s(r)\|_2
\ge c|t-t_0|.
$$

The distance is zero at $t_0$. In particular, the crossing is isolated: for $t\in J$,

$$
0<|t-t_0|<\delta\quad\Longrightarrow\quad u(t)\notin\Sigma.
$$

The estimate does not assume that $\Sigma$ is closed or compact, or that the infimum is attained.

## Depends on

- [The Euclidean plane](plane.md)
- [Homeomorphism](../../../Topology/topological-spaces/homeomorphism.md)
- [Subspace topology](../../../Topology/topological-spaces/lattice-of-topologies-and-induced-topologies/subspace-topology.md)
- [A derivative vector at a point](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)
- [Distance to a set, defined by an infimum](../../../Topology/metric-spaces/distance-to-a-set.md)

## Proof depends on

- [Linear lower separation of two transverse parametrized arcs at one pair](linear-lower-separation-of-two-transverse-parametrized-arcs-at-one-pair.md)
- [A function with a derivative at a point is continuous there](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md)
- [The triangle inequality in a normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Sources

The distance estimate and isolation conclusion are derived here. The inherited credit to the linked definitions concerns only the conventions for the arc topology and the velocity vectors (not read; unverified).
