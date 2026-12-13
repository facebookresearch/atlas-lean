# Mustafa–Ray local-search PTAS for geometric hitting set

Local search with exchanges of O(1/ε²) points is a polynomial-time approximation scheme for hitting a finite family of pseudodisks, or more generally of r-admissible regions, by points in the plane, and, after fixing one point of the solution, for hitting halfspaces by points in three-space.

**Theorem (Mustafa and Ray, 2010).** Let $P$ be a finite set of $n$ points and $\mathcal{D}$ a finite list of $m$ regions, each containing at least one point of $P$ (otherwise no hitting set exists, which is detected in $O(nm)$ membership tests). A *hitting set* is $H \subseteq P$ meeting every region; $\mathrm{OPT}$ is the least size. For an integer $k \ge 1$, a hitting set $H$ is *$k$-locally optimal* if for no $j \le k$ can $j$ points of $H$ be replaced by at most $j - 1$ points of $P$ leaving a hitting set. Membership of a point in a region is a unit-cost test. If $\mathcal{D} = \emptyset$ then $\mathrm{OPT} = 0$ and both algorithms below first return $\emptyset$; so assume $\mathcal{D} \ne \emptyset$, which together with the standing assumption gives $P \ne \emptyset$ and $\mathrm{OPT} \ge 1$. There is an absolute constant $C \ge 1$ such that for every $0 < \varepsilon \le 1$, with $k = \lceil C \varepsilon^{-2} \rceil$:

(i) If $P \subset \mathbb{R}^2$ and $\mathcal{D}$ is $\rho$-admissible for a fixed even $\rho$ (each region is bounded by a Jordan curve, any two boundaries cross in at most $\rho$ points, and both differences of any two regions are connected; pseudodisks are $2$-admissible), then every $k$-locally optimal hitting set has size at most $(1 + \varepsilon)\, \mathrm{OPT}$; local search started from $P$ finds one in $O(m\, n^{2k+1})$ time.

(ii) If $P \subset \mathbb{R}^3$ and $\mathcal{D}$ consists of closed or open halfspaces, then running local search, for each $o \in P$, on the points $P \setminus \{o\}$ and the regions not containing $o$, adding $o$, and returning the smallest of these $n$ hitting sets gives size at most $(1 + \varepsilon)\, \mathrm{OPT}$, in $m\, n^{O(\varepsilon^{-2})}$ time.

## Expansion

Abstract core. A range space satisfies the *locality condition* if for any disjoint $R, B \subseteq P$ there is a planar bipartite graph on $R \cup B$ such that every region meeting both $R$ and $B$ contains a point of $R$ and a point of $B$ joined by an edge; the condition passes to subfamilies of regions and subsets of points. Let $R$ be optimal and $B$ $k$-locally optimal; removing $I = R \cap B$ together with the regions it hits leaves disjoint hitting sets $R' = R \setminus I$ and $B' = B \setminus I$ of the reduced instance, and $B'$ remains $k$-locally optimal there. With the locality graph $G$, for every $B'' \subseteq B'$ the set $(B' \setminus B'') \cup N_G(B'')$ is a hitting set, so $|N_G(B'')| \ge |B''|$ whenever $|B''| \le k$. The planar expansion theorem then gives $|B'| \le (1 + c/\sqrt{k})|R'|$: reduce to a quadrangulation, assign the blue vertices to faces of the auxiliary red triangulation with at most seven per face (orienting a planar dual graph with in-degree at most three, possible since planar graphs have at most $3v - 6$ edges), apply Frederickson's $r$-division with $r$ proportional to $k$, and use the expansion inside each part. The cases $|R'| \le 1$ follow directly from the expansion property with $k \ge 2$.

Geometry. For $\rho$-admissible regions the locality graph is the Pyrga–Ray construction. For halfspaces, a slight perturbation of the points, with each halfspace replaced by a nearby one containing the same points, puts the points in general position without changing the instance. For a fixed $o$, consider the halfspaces not containing $o$: join red–blue edges of the convex hull of $R \cup B$ (facets triangulated), map each interior point to the facet through which the ray from $o$ through it leaves the hull beyond it (a halfspace containing the point but not $o$ contains that exit point, hence a corner of the facet), and connect it to at most three facet corners, using a Radon-partition argument to show that at most one blue point per facet needs all three; the graph embeds on the hull boundary. Since $\mathcal{D} \ne \emptyset$, every optimal solution is nonempty, so some anchor $o \in P$ belongs to an optimal solution; for that $o$ the reduced optimum is at most $\mathrm{OPT} - 1$, so the returned set has size at most $1 + (1 + \varepsilon)(\mathrm{OPT} - 1) \le (1 + \varepsilon)\mathrm{OPT}$. Each local-search step lowers the size, and checking all exchanges costs $O(m\, n^{2k})$ per step.

Key unstated prerequisites needed before this node is ready for formalization:

- The locality condition and the planar expansion theorem for bipartite planar graphs
- Planar $r$-divisions and low in-degree orientations of planar graphs
- Locality graphs for $\rho$-admissible regions (Pyrga–Ray) and for halfspaces in three dimensions (convex hull embedding, Radon partitions)

## Depends on

- [Approximation algorithms and approximation ratios](../../../approximation-algorithms/approximation-algorithms-and-approximation-ratios.md)

## Proof depends on

- [Approximation algorithms and approximation ratios](../../../approximation-algorithms/approximation-algorithms-and-approximation-ratios.md)
- [Edge and face bounds for planar graphs](../../../../GraphTheory/planar-graphs-and-minors/edge-and-face-bounds-for-planar-graphs.md)

## Sources

- N. H. Mustafa and S. Ray, "Improved results on geometric hitting set problems", *Discrete & Computational Geometry* 44 (2010), 883–895, [https://doi.org/10.1007/s00454-010-9285-9](https://doi.org/10.1007/s00454-010-9285-9) (main theorem on local search for halfspaces in three dimensions and admissible regions in the plane, with the planar expansion theorem).
- N. H. Mustafa and S. Ray, "PTAS for geometric hitting set problems via local search", *Proceedings of the 25th ACM Symposium on Computational Geometry* (SoCG 2009), 17–22, [https://doi.org/10.1145/1542362.1542367](https://doi.org/10.1145/1542362.1542367) (Theorems 1.1 and 1.2, the locality condition and Claim 2.1 in Section 2, and Section 3).
