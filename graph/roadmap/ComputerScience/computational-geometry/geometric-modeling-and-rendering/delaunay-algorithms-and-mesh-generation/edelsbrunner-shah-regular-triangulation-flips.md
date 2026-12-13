# Edelsbrunner–Shah incremental flipping for regular triangulations

Inserting weighted points one at a time into a regular triangulation, discarding redundant points and flipping locally non-regular link facets, never gets stuck and builds the regular triangulation in any fixed dimension, in expected O(n log n + n^⌈d/2⌉) time for a random insertion order.

**Theorem (Edelsbrunner and Shah, 1996).** Fix $d \ge 2$. Let $S$ be a set of $n \ge 1$ points of $\mathbb{R}^d$ with real weights $w_p$, and write $p^+ = (p, |p|^2 - w_p) \in \mathbb{R}^{d+1}$. Assume general position: every $d+1$ points of $S$ are affinely independent and no $d+2$ of the lifted points lie on a common non-vertical hyperplane. The *regular triangulation* $\mathcal{R}(S)$ is the vertical projection of the lower faces of $\operatorname{conv}\{p^+ : p \in S\}$; it triangulates $\operatorname{conv}(S)$, and its vertices are the *nonredundant* points ($p$ is *redundant* if $p^+$ is not a vertex of that lower hull). Write simplices by their vertex sets. In a triangulation, a $(d-1)$-simplex $\sigma$ shared by the $d$-simplices $\sigma \cup \{a\}$ and $\sigma \cup \{b\}$ is *locally regular* if $b^+$ lies strictly above the hyperplane through the lifts of $\sigma \cup \{a\}$ (a facet with only one incident $d$-simplex counts as locally regular); it is *flippable* if, for $T = \sigma \cup \{a, b\}$, the simplices of the current triangulation spanned by subsets of $T$ have union $\operatorname{conv}(T)$, and *flipping* it replaces these simplices by the other triangulation of the $d+2$ points of $T$.

The algorithm starts from a $d$-simplex on a set $S_0$ of $d+1$ symbolic points at infinity with weight $0$ that encloses $S$, so that $\mathcal{R}(S)$ consists of the simplices of $\mathcal{R}(S_0 \cup S)$ not incident to $S_0$. It inserts $p_1, \dots, p_n$ in turn: it locates the $d$-simplex $\tau$ of the current triangulation that contains $p_i$; if $p_i^+$ lies above the hyperplane through the lifts of the vertices of $\tau$, then $p_i$ is redundant and is discarded; otherwise it splits $\tau$ into $d+1$ simplices with apex $p_i$ and then, as long as some *link facet* of $p_i$ (a $(d-1)$-simplex $\sigma$ with $\sigma \cup \{p_i\}$ a current $d$-simplex) is not locally regular, it flips a link facet of $p_i$ that is not locally regular and is flippable. Then:

(i) whenever a link facet of $p_i$ is not locally regular, one such facet is flippable, so the algorithm never gets stuck; each insertion performs finitely many flips, and after the insertion of $p_i$ (or its discarding) the current triangulation is $\mathcal{R}(S_0 \cup \{p_1, \dots, p_i\})$; in particular the final triangulation restricted to simplices not incident to $S_0$ is $\mathcal{R}(S)$;

(ii) if the insertion order is a uniformly random permutation and points are located with the history DAG of all simplices created and destroyed, then for every input as above the expected running time is $O(n \log n + n^{\lceil d/2 \rceil})$, the expectation being over the random order only, with arithmetic operations and predicate evaluations at unit cost and the constant depending on $d$.

Discarding a point that is redundant among the points inserted so far is safe, because adding points only lowers the lower hull, so it stays redundant in $S$. Not every facet that fails to be locally regular is flippable, and in the plane there are triangulations of weighted points from which no flip makes progress although they are not regular; the theorem asserts flippability only for link facets of the point being inserted, reached by this incremental process. The source removes the general-position assumption computationally by simulation of simplicity.

## Expansion

Two facts drive correctness. First, a triangulation whose vertex set contains all nonredundant points and all of whose facets are locally regular is the regular triangulation. Second, for a point $y$ of $\operatorname{conv}(S)$ off all hyperplanes spanned by $d$ points, the function $f_y(\sigma)$, the power of $y$ with respect to the orthogonal sphere of $\sigma$, is maximized over all $d$-simplices containing $y$ exactly by the simplex of $\mathcal{R}(S)$. By induction on the flips performed while inserting $p_i$, every flip involves $p_i$ and destroys a $d$-simplex of $\mathcal{R}(S_0 \cup \{p_1,\dots,p_{i-1}\})$, so every simplex not incident to $p_i$ is old and regular and only link facets can fail to be locally regular. Each flip increases $f_y$ for $y$ in the interior of $\operatorname{conv}(T)$ and leaves it unchanged elsewhere, so no simplex is created twice and the loop terminates.

For flippability, consider the star of $p_i$ (a star-shaped polytope whose boundary facets are the link facets) and the simplices outside it across link facets that are not locally regular; the one minimizing $f$ is shown, by following a ray from $p_i$ through the relative interior of a link facet and using the monotonicity of $f$ along it, to form together with $p_i$ a flippable configuration. The expected time bound follows from the Clarkson–Shor backwards analysis of the number of simplices created, the upper bound theorem for the size of regular triangulations, and the cost of locating through the history DAG.

Key unstated prerequisites needed before this node is ready for formalization:

- Regular triangulations as projections of lower convex hulls of lifted weighted points, and power distance
- Bistellar flips of $d+2$ points in $\mathbb{R}^d$ and their two triangulations (Radon partitions)
- Randomized incremental construction with history DAGs and backwards analysis
- The upper bound theorem for the number of faces of polytopes

## Depends on

- [Power diagram](../../voronoi-diagrams/power-diagram.md)
- [Power diagrams are projections of convex polyhedral surfaces](../../voronoi-diagrams/power-diagrams-are-projections-of-convex-polyhedral-surfaces.md)
- [Randomized incremental Delaunay triangulation](../../delaunay-triangulations/randomized-incremental-delaunay-triangulation.md)

## Proof depends on

- [Power diagram](../../voronoi-diagrams/power-diagram.md)
- [Power diagrams are projections of convex polyhedral surfaces](../../voronoi-diagrams/power-diagrams-are-projections-of-convex-polyhedral-surfaces.md)
- [Randomized incremental Delaunay triangulation](../../delaunay-triangulations/randomized-incremental-delaunay-triangulation.md)

## Sources

- H. Edelsbrunner and N. R. Shah, "Incremental topological flipping works for regular triangulations", *Algorithmica* 15(3) (1996), 223–241, [https://doi.org/10.1007/bf01975867](https://doi.org/10.1007/bf01975867) (Section 7, the algorithm; Section 8, correctness (Lemma 8.1); Section 9, analysis; the abstract states the expected time).
