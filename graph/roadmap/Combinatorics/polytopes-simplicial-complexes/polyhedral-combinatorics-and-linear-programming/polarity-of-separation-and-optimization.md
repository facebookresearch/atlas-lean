# Polarity of separation and optimization

For a rational polyhedron containing the origin, its polar is again a rational polyhedron whose bipolar recovers the original set, and a strong optimization oracle for one directly implements a strong separation oracle for the other.

Let $n \ge 1$ and let $P \subseteq \mathbb{R}^n$ be a rational polyhedron with $0 \in P$. Its **polar** is

$$
P^\circ = \{ y \in \mathbb{R}^n : y^\top x \le 1 \text{ for all } x \in P \}.
$$

Then:

1. $P^\circ$ is a rational polyhedron containing $0$, and $(P^\circ)^\circ = P$.
2. For every $c \in \mathbb{Q}^n$, one has $c \in P^\circ$ if and only if $\sup_{x \in P} c^\top x \le 1$.
3. Whenever $c \notin P^\circ$, a strong optimization oracle on $P$ queried at $c$ returns either a point $x^* \in P \cap \mathbb{Q}^n$ with $c^\top x^* > 1$ (so $x^*$ strictly separates $c$ from $P^\circ$, since $y^\top x^* \le 1 < c^\top x^*$ for all $y \in P^\circ$) or a ray $d \in \operatorname{rec}(P) \cap \mathbb{Q}^n$ with $c^\top d > 0$ (which also separates $c$ from $P^\circ$, since $y^\top d \le 0 < c^\top d$ for all $y \in P^\circ$).

Consequently, strong separation over $P^\circ$ reduces in a single oracle call to strong optimization over $P$, and by $(P^\circ)^\circ = P$ strong separation over $P$ reduces to strong optimization over $P^\circ$.

## Proof idea

Write $P = \operatorname{conv}(V) + \operatorname{cone}(R)$ with finite rational $V, R$ ($0 \in P$ ensures $V \ne \emptyset$) via Minkowski–Weyl. Then $y \in P^\circ$ if and only if $y^\top v \le 1$ for all $v \in V$ and $y^\top r \le 0$ for all $r \in R$, showing $P^\circ$ is a rational polyhedron containing $0$. Bipolarity $(P^\circ)^\circ = P$ follows from strong linear programming duality (or Farkas' lemma): if $x_0 \notin P$, some valid inequality $a^\top x \le \beta$ has $a^\top x_0 > \beta$; since $0 \in P$, $\beta \ge 0$; if $\beta > 0$ then $y = a / \beta \in P^\circ$ satisfies $y^\top x_0 > 1$, and if $\beta = 0$ then $a^\top x_0 > 0$ so $y = t a \in P^\circ$ satisfies $y^\top x_0 > 1$ for any $t > 1 / (a^\top x_0)$. Parts (2) and (3) follow immediately from the definition of $P^\circ$.

## Depends on

- [Well-described polyhedra and separation/optimization oracles](well-described-polyhedra-and-oracles.md)
- [Polar of a set](../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/polar-sets/polar-set.md)

## Proof depends on

- [Minkowski–Weyl decomposition theorem for polyhedra](minkowski-weyl-polyhedron-decomposition.md)
- [Strong linear programming duality](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/strong-linear-programming-duality.md)
- [Polar of a set](../../../Analysis/convex-analysis-and-variations/convex-cones-polars-and-convex-topology/polar-sets/polar-set.md)

## Sources

- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial Optimization*, 2nd corrected ed., Algorithms and Combinatorics 2, Springer, 1993, §0.1 and §4.4 Lemma (4.4.1), <https://doi.org/10.1007/978-3-642-78240-4>
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (paperback 1998), Ch. 9 (§9.1, pp. 112–113), <https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326>
