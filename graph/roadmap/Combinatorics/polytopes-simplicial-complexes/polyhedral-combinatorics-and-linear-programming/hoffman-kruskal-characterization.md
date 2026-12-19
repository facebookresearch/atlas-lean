# Hoffman–Kruskal characterization of total unimodularity

An integer matrix $A$ is totally unimodular if and only if for every integer right-hand side $b$, every vertex of the polyhedron $\{ x \ge 0 : A x \le b \}$ is integral.

Let $m, n \ge 0$ and let $A \in \mathbb{Z}^{m \times n}$. The following conditions are equivalent:

1. $A$ is totally unimodular (every square submatrix of $A$ has determinant in $\{-1, 0, 1\}$).
2. For every $b \in \mathbb{Z}^m$, every extreme point (vertex) of

$$
P(A, b) = \{ x \in \mathbb{R}^n : A x \le b,\; x \ge 0 \}
$$

belongs to $\mathbb{Z}^n$.

3. For all $b_1, b_2 \in (\mathbb{Z} \cup \{-\infty, +\infty\})^m$ and $l, u \in (\mathbb{Z} \cup \{-\infty, +\infty\})^n$, every extreme point of $\{ x \in \mathbb{R}^n : b_1 \le A x \le b_2,\; l \le x \le u \}$ belongs to $\mathbb{Z}^n$.

## Proof idea

For (1) $\Rightarrow$ (3) $\Rightarrow$ (2), stacking $A$, $-A$, $I$, and $-I$ preserves total unimodularity, and every extreme point is the unique solution of a nonsingular $n \times n$ subsystem of tight rows, which is integral by Cramer's rule since its determinant is $\pm 1$. For (2) $\Rightarrow$ (1), let $B$ be any nonsingular $k \times k$ submatrix of $A$ ($1 \le k \le \min(m, n)$) and let $v \in \mathbb{Z}^k$ be arbitrary. Extending $B$ to an $m \times n$ setting by fixing variables outside the columns of $B$ to $0$, choose $z \in \mathbb{Z}^k$ large enough that $y := B^{-1} v + z \ge 0$, and define $b \in \mathbb{Z}^m$ so that $b$ equals $v + B z = B y$ on the rows of $B$ and is sufficiently large on all remaining rows that those inequalities are strictly satisfied at $(y, 0)$. Then $(y, 0)$ is a vertex of $\{ x \ge 0 : A x \le b \}$, so by (2) we have $y \in \mathbb{Z}^k$ and hence $B^{-1} v \in \mathbb{Z}^k$. Since this holds for every $v \in \mathbb{Z}^k$, $B^{-1}$ is an integer matrix, whence $\det(B) \in \{-1, 1\}$.

## Depends on

- [Basic feasible points are the extreme points](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/is-basic-pt-iff-mem-extreme-points.md)
- [Totally unimodular systems have integer solutions](../../../LinearAlgebra/special-matrices/exists-int-vec.md)
- [Totally unimodular systems have integral vertices](../../../Geometry/convex-geometry/linear-and-integer-optimization/total-dual-integrality/totally-unimodular-systems-have-integral-vertices.md)

## Proof depends on

- [Basic feasible points are the extreme points](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/is-basic-pt-iff-mem-extreme-points.md)
- [Totally unimodular systems have integral vertices](../../../Geometry/convex-geometry/linear-and-integer-optimization/total-dual-integrality/totally-unimodular-systems-have-integral-vertices.md)
- [Linear programming integrality](../../../Geometry/convex-geometry/linear-and-integer-optimization/exists-int-vec-of-basic-feasible.md)
- [Totally unimodular systems have integer solutions](../../../LinearAlgebra/special-matrices/exists-int-vec.md)

## Sources

- A. J. Hoffman and J. B. Kruskal, "Integral boundary points of convex polyhedra", in *Linear Inequalities and Related Systems*, Annals of Mathematics Studies 38, Princeton University Press, 1956, 223–246, Theorem 2, <https://doi.org/10.1515/9781400881987-014>
- A. Schrijver, *Theory of Linear and Integer Programming*, Wiley, 1986 (paperback 1998), Ch. 19, <https://www.wiley.com/en-us/Theory+of+Linear+and+Integer+Programming-p-9780471982326>
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Graduate Texts in Mathematics 271, Springer, 2014, Ch. 4, <https://doi.org/10.1007/978-3-319-11008-0>
