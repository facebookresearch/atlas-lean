# Clarkson–Shor bound on the at-most-k level

In a simple arrangement of n nonvertical hyperplanes in fixed dimension d, at most a constant times n to the floor of d/2 times (k+1) to the ceiling of d/2 vertices have at most k hyperplanes below them; dually, the same bound counts the at-most-k facets and at-most-k sets of a point set.

**Theorem (Clarkson and Shor, 1989).** Let $d \ge 2$ be fixed and let $H$ be a set of $n \ge d$ nonvertical hyperplanes in $\mathbb{R}^d$ in general position: every $d$ of them meet in exactly one point and no $d+1$ of them have a common point. A *vertex* is a point lying on $d$ hyperplanes of $H$; its *level* is the number of hyperplanes of $H$ lying strictly below it, where $x_d = a \cdot x' + \beta$ ($x' = (x_1, \dots, x_{d-1})$) lies strictly below $v$ if $a \cdot v' + \beta < v_d$. There is a constant $C_d$ such that for every integer $0 \le k \le n$ the number of vertices of level at most $k$ is at most $C_d\, n^{\lfloor d/2 \rfloor} (k+1)^{\lceil d/2 \rceil}$. Consequently, for every set $S$ of $n \ge 1$ points of $\mathbb{R}^d$ in general position (every at most $d+1$ of them affinely independent) and every $0 \le k \le n$:

(i) the number of *$(\le k)$-facets* of $S$, that is, pairs $(F, h)$ with $F \subseteq S$, $|F| = d$, and $h$ one of the two open halfspaces bounded by the hyperplane $\operatorname{aff} F$ with $|h \cap S| \le k$, is at most $2C_d\, n^{\lfloor d/2 \rfloor}(k+1)^{\lceil d/2 \rceil}$; (ii) the number of *$(\le k)$-sets* of $S$, the subsets $T \subseteq S$ with $|T| \le k$ and $T = S \cap h$ for some open halfspace $h$, is at most $C'_d\, n^{\lfloor d/2 \rfloor}(k+1)^{\lceil d/2 \rceil}$ for a constant $C'_d$.

The source proves the facet count as Theorem 3.1 (for $k > 1$, as $k/n \to 0$) and the set count as $g_{k,d}(n) = O(n^{\lfloor d/2 \rfloor}k^{\lceil d/2 \rceil})$ as $n/k \to \infty$ (Corollary 3.3); for $k \ge \eta n$ with fixed $\eta > 0$ the uniform form is immediate because $n$ points have $O(n^d)$ halfspace-cut subsets. The source also records a matching lower bound $\Omega(n^{\lfloor d/2 \rfloor}k^{\lceil d/2 \rceil})$ as $n/k \to \infty$ (Lemma 3.4, realized by cyclic polytopes), with proof omitted there; it is not part of this statement.

## Expansion

*Sampling.* Keep each hyperplane independently with probability $p = 1/(k+1)$, giving a random $R \subseteq H$. A vertex $v$ of level $j \le k$ is a level-$0$ vertex of the arrangement of $R$ exactly when its $d$ defining hyperplanes are kept and the $j$ hyperplanes below it are not, which has probability $p^d(1-p)^j \ge p^d (k/(k+1))^k \ge p^d/e$. Level-$0$ vertices of $R$ are vertices of the polyhedron $\{x : x \text{ lies on or below every } h \in R\}$; intersecting it with a box containing all its vertices gives a polytope with at most $|R| + 2d$ facets, so by the upper bound theorem there are at most $C(|R| + 2d)^{\lfloor d/2 \rfloor}$ of them. Since $|R|$ is binomial, $\mathbb{E}(|R| + 2d)^{\lfloor d/2 \rfloor} = O((np + 1)^{\lfloor d/2 \rfloor})$, and $np + 1 \le 3n/(k+1)$ because $k + 1 \le 2n$. Comparing expectations, the number of vertices of level at most $k$ is $O((k+1)^d (n/(k+1))^{\lfloor d/2 \rfloor}) = O(n^{\lfloor d/2 \rfloor}(k+1)^{\lceil d/2 \rceil})$. No fixed sample size is used, so the case $k = n$ needs no separate treatment.

*Duality.* Rotate $S$ so that no hyperplane spanned by $d$ of its points is vertical and the projections of any $d$ points to the first $d-1$ coordinates are affinely independent (a generic rotation; the counts are rotation invariant). Map $p \in S$ to the hyperplane $p^* = \{(a, \beta) : \beta = p_d - a \cdot p'\}$; then $p$ lies in the open lower halfspace $\{x_d < a \cdot x' + \beta\}$ exactly when $p^*$ lies strictly below $(a, \beta)$, and the dual arrangement is simple. A lower $(\le k)$-facet $(F, h)$ becomes a vertex of level $|h \cap S| \le k$, and upper halfspaces are handled by reflecting $x_d$, giving (i). For (ii), a subset cut off by a vertical halfspace is also cut off by a slightly tilted one, and a lower one corresponds injectively to a cell of the dual arrangement of level at most $k$; every cell is a pointed polyhedron (the normals span $\mathbb{R}^d$ when $n \ge d$), the hyperplanes strictly below a vertex of its closure are strictly below the cell, and each vertex lies in the closure of exactly $2^d$ cells, so there are at most $2^d$ times as many such cells as vertices of level at most $k$; for $n < d$ there are at most $2^n < 2^d$ subsets.

Key unstated prerequisites needed before this node is ready for formalization:

- Upper bound theorem in polyhedral form: a polyhedron in $\mathbb{R}^d$ defined by $m$ halfspaces has $O(m^{\lfloor d/2 \rfloor})$ vertices
- Moment bound $\mathbb{E}(X + 2d)^{m} = O((np + 1)^{m})$ for a binomial variable $X \sim \mathrm{Bin}(n, p)$ and fixed $m$
- Point–hyperplane duality reversing above and below, and invariance of the counts under rotations
- In a simple arrangement whose normals span $\mathbb{R}^d$, every cell is pointed and every vertex lies in the closure of exactly $2^d$ cells

## Depends on

None.

## Proof depends on

- [Upper bound theorem (McMullen)](../../../Combinatorics/polytopes-simplicial-complexes/face-numbers-of-convex-polytopes/upper-bound-theorem.md)

## Sources

- K. L. Clarkson and P. W. Shor, "Applications of random sampling in computational geometry, II", *Discrete & Computational Geometry* 4 (1989), 387–421, [https://doi.org/10.1007/bf02187740](https://doi.org/10.1007/bf02187740) (Theorem 3.1, Corollary 3.3 and Lemma 3.4 in Section 3.1).
