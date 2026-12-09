# A linear upper bound for thrackle edges

If a graph on $n>3$ vertices has a thrackle drawing in the plane and has $m$ edges, then

$$m\le 1.3984\,n.$$

This is a proved upper bound for drawings by arcs, not just straight segments. It is weaker than the proposed bound $m\le n$.

## Depends on

- [The one-meeting rule for thrackle drawings](the-one-meeting-rule-for-thrackle-drawings.md): incident edges have no second meeting, and nonincident edges cross exactly once. Smooth arcs with distinct tangent lines at their meeting satisfy the topological no-tangency condition used in the bound.

## Proof depends on

Fulek and Pach prove that a thrackle contains at most one triangle and that a triangle-free thrackle on $n>3$ vertices has at most $1.3984(n-1)$ edges. If there is a triangle, delete one of its edges and retain all $n$ vertices. The remaining drawing is a triangle-free thrackle. Restoring the edge gives at most $1.3984(n-1)+1<1.3984n$ edges. When there is no triangle, the triangle-free estimate already suffices.

## Expansion

Separate the at-most-one-triangle lemma from the triangle-free estimate. The latter uses a parity embedding and a discharging argument; the edge deletion alone gives no numerical bound.

## Sources

- R. Fulek and J. Pach, [*Thrackles: An Improved Upper Bound*](https://doi.org/10.1007/978-3-319-73915-1_14), in *Graph Drawing and Network Visualization*, pp. 160–166; [authors’ version](https://arxiv.org/abs/1708.08037), Theorem 1 and §3, Lemmas 1 and 2.
