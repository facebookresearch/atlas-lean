# Halperin–Sharir single-cell bound in three dimensions

A single cell in an arrangement of n algebraic surface patches of constant description complexity in general position in three-space has complexity O(n^{2+epsilon}) for every epsilon greater than zero.

**Theorem (Halperin and Sharir, 1995).** Let $b \ge 1$ be fixed. A *surface patch of description complexity $b$* is a closed, connected, two-dimensional set $\sigma \subset \mathbb{R}^3$ contained in the zero set $Z(F)$ of a polynomial $F$ of degree at most $b$ and cut out of $Z(F)$ by at most $b$ polynomial inequalities of degree at most $b$. Its relative boundary is then the union of $O(1)$ *boundary strata*: open algebraic arcs and finitely many *boundary vertices* (endpoints of arcs, including corners where two trimming curves meet), the number of strata being bounded by a function of $b$. Let $\Sigma$ be a set of $n \ge 1$ such patches, *in general position* in the sense that the coefficients of all polynomials used to define the patches are algebraically independent over $\mathbb{Q}$ (so no coincidences among the patches, their pairwise and triple intersections and their relative boundaries occur beyond those forced by dimension counting). For $x \in \mathbb{R}^3$ let $\Lambda(x)$ record the patches containing $x$ and, for every patch, the boundary strata of that patch (arcs or boundary vertices) containing $x$. The *faces* of the arrangement $\mathcal{A}(\Sigma)$ are the connected components of the sets $\{x : \Lambda(x) = \Lambda\}$, and the *cells* are the faces with no patch containing them, that is, the connected components of $\mathbb{R}^3 \setminus \bigcup \Sigma$. For every $\varepsilon > 0$ there is $C = C(b, \varepsilon)$ such that, for every cell $c$, the number of faces of dimensions $0$, $1$ and $2$ (vertices, edges and two-dimensional faces) contained in the boundary of $c$ is at most $C\, n^{2 + \varepsilon}$.

General position ensures that two patches meet along curves, three patches meet in finitely many points, and no point lies on four patches or on a patch boundary and two other patches. So the vertices are the points lying on three patches, the points where a boundary arc of one patch meets another patch, and the boundary vertices of the patches; a corner of a single patch, where two of its trimming curves meet transversally, is a vertex of its own even though it lies on no other patch, and it separates the two boundary arcs incident to it into different edges. There are $O(n)$ boundary vertices and they are counted among the vertices of the cell. The paper also bounds the zone of an additional surface by the same method; that bound is not part of this statement.

## Expansion

It suffices to bound the vertices of the cell (strata of dimension $0$ with their incidences, the patch corners contributing only $O(n)$): the numbers of edges and two-dimensional faces on its boundary exceed the number of vertices by at most $O(n^2)$, which accounts for faces bounded only by closed curves and for the intersection curves of pairs of patches. The vertices are classified by the local shape of the cell near them. Vertices that are locally extreme in a fixed direction along an incident edge are charged to vertices of lower envelopes of subfamilies of the patches, and are bounded by the $O(n^{2+\varepsilon})$ lower-envelope bound in three dimensions. The remaining vertices are handled by a recursive argument on random samples of the patches, in which a Clarkson–Shor estimate controls the vertices close to the cell. The resulting recurrence solves to $O(n^{2+\varepsilon})$.

Key unstated prerequisites needed before this node is ready for formalization:

- Semialgebraic surface patches of constant description complexity, the general-position convention, and the face stratification of their arrangement
- Sharir's $O(n^{d-1+\varepsilon})$ bound for lower envelopes, used for $d = 3$
- Clarkson–Shor random sampling for vertices of arrangements of surface patches
- The one-dimensional analogue: lower envelopes of partially defined functions and Davenport–Schinzel sequences

## Depends on

None.

## Proof depends on

- [Sharir's almost-tight bound for lower envelopes in higher dimensions](sharir-lower-envelopes-in-higher-dimensions.md)
- [Lower envelopes of partially defined functions](lower-envelopes-of-partially-defined-functions.md)
- [Lower envelopes of functions are Davenport–Schinzel sequences](lower-envelopes-of-functions-are-davenport-schinzel-sequences.md)

## Sources

- D. Halperin and M. Sharir, "Almost tight upper bounds for the single cell and zone problems in three dimensions", *Discrete & Computational Geometry* 14 (1995), 385–410, [https://doi.org/10.1007/bf02570714](https://doi.org/10.1007/bf02570714) (main theorem).
