# First exit from a bounded open convex set

Let $U$ be a bounded open convex subset of a real normed vector space $E$. Take $z \in \overline U$ and $d \in E$ with $d \ne 0$.
Suppose $z + s d \in U$ for some $s > 0$.

There is a unique $\tau > 0$ such that

$$
\{t > 0 : z + t d \in U\} = (0,\tau), \qquad
\{t > 0 : z + t d \in \overline U\} = (0,\tau].
$$

Thus $z + \tau d$ is the only boundary point at positive time, even when $z$ itself is on the boundary.

## Depends on

- [Normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Convex set](../../../Geometry/convex-geometry/convex-set.md)
- [Closure of a subset](../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)
- [Boundary of a subset](../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md)

## Proof depends on

- [The least-upper-bound property](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/has-least-upper-bound-property.md), for the notion of order completeness used for $\mathbb R$
- [A least upper bound belongs to the closure](../../../Topology/ordered-topological-spaces/a-supremum-lies-in-the-closure-of-a-nonempty-set/a-least-upper-bound-belongs-to-the-closure.md)
- [A continuous map sends the closure of a set into the closure of its image](../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-image-of-closure.md)

## Expansion

Record the open segment theorem for a convex set: the open segment joining an interior point to a point of the closure lies in the interior, without a finite dimension assumption.

## Sources

The result for an entering ray and both parameter intervals is derived here.
