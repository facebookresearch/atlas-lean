# Streinu's pseudo-triangulation mechanisms for expansive motions

For a planar point set in general position, pointed pseudo-triangulations have exactly 2n − 3 edges and are minimally infinitesimally rigid; deleting a convex hull edge leaves a mechanism with one degree of freedom modulo rigid motions, which has a nontrivial expansive infinitesimal motion.

**Theorem (Streinu, 2000; journal version 2005).** Let $P = \{p_1, \dots, p_n\} \subset \mathbb{R}^2$ with $n \ge 3$, no three points on a line (so $P$ is not contained in a line). A *pseudo-triangle* is a simple polygon with exactly three convex vertices (interior angle less than $\pi$); a *pseudo-triangulation* of $P$ is a subdivision of $\operatorname{conv}(P)$ into pseudo-triangles by a non-crossing straight-line graph with vertex set $P$; a vertex of such a graph is *pointed* if some angle between two consecutive incident edges exceeds $\pi$, and the pseudo-triangulation is *pointed* if all its vertices are. For a graph with vertex set $P$ and edge set $E$, an *infinitesimal flex* is a vector $v = (v_1, \dots, v_n) \in (\mathbb{R}^2)^n$ with $\langle p_i - p_j, v_i - v_j \rangle = 0$ for every edge $ij \in E$. The *trivial* flexes are the flexes of the complete graph, that is, the restrictions to $P$ of infinitesimal rigid motions of the plane; they form a space of dimension $3$. The *degree of freedom* of the framework is the dimension of its space of flexes minus $3$, and the framework is *infinitesimally rigid* if this number is $0$. A flex is *expansive* if $\langle p_i - p_j, v_i - v_j \rangle \ge 0$ for all pairs $i, j$. Then:

(i) every pseudo-triangulation of $P$ has at least $2n - 3$ edges, with equality if and only if it is pointed;

(ii) every pointed pseudo-triangulation of $P$ is minimally infinitesimally rigid: it is infinitesimally rigid, and deleting any one of its edges leaves a framework with degree of freedom $1$;

(iii) if $p_a p_b$ is a convex hull edge of a pointed pseudo-triangulation, deleting it leaves a framework with degree of freedom $1$ that has a nontrivial expansive flex $v$; every such $v$ satisfies $\langle p_a - p_b, v_a - v_b \rangle > 0$, and every flex of this framework is a trivial flex plus a real multiple of $v$.

Degrees of freedom are counted modulo the three-dimensional space of trivial flexes; for a framework in the plane these are always present. The source also follows the one-degree-of-freedom motion globally, flipping an edge whenever the pseudo-triangulation degenerates, to obtain expansive motions of polygonal chains; that application, which reproves the carpenter's rule theorem, is not part of the statement here.

## Expansion

For (i) and the count in (ii), let a non-crossing graph on $P$ be connected with $e$ edges and $f$ bounded faces, and let $a_+$ and $a_-$ be the numbers of angles larger and smaller than $\pi$ between consecutive edges (no angle equals $\pi$ by general position). Then $a_+ + a_- = 2e$, Euler's formula gives $e = n + f - 1$, pointedness means $a_+ = n$, and every bounded face has at least three convex angles, with exactly three for a pseudo-triangle; combining these yields $e \le 2n - 3$ for pointed non-crossing graphs, with equality exactly for pointed pseudo-triangulations, and $e \ge 2n - 3$ for pseudo-triangulations, with equality exactly when pointed. For (ii), a framework with $2n - 3$ edges is infinitesimally rigid if and only if its rigidity matrix has independent rows, that is, if it carries no nonzero self-stress; Streinu excludes self-stresses of pointed pseudo-triangulations with the Maxwell–Cremona lifting, a nonzero stress lifting to a polyhedral terrain incompatible with pointedness. Deleting an edge then removes one independent row, leaving degree of freedom $1$.

For (iii), adding a strut between any two non-adjacent vertices of the mechanism produces a framework with a unique self-stress up to scaling, and the Maxwell–Cremona argument determines its sign pattern; this shows that the one-dimensional flex direction lengthens every non-edge in one of its two orientations, which is the expansive flex. The strict increase of the deleted hull edge follows, since a flex not changing its length would be a flex of the rigid pseudo-triangulation and hence trivial. These are the stress and lifting techniques introduced for the carpenter's rule theorem, which Streinu adapted to pseudo-triangulations; Rote, Santos and Streinu rederive (ii) and (iii) from the polytope of expansive motions.

Key unstated prerequisites needed before this node is ready for formalization:

- Infinitesimal flexes, the rigidity matrix, trivial flexes and self-stresses of planar frameworks
- The Maxwell–Cremona correspondence between self-stresses and polyhedral liftings
- Euler's formula and angle counting for pointed non-crossing geometric graphs

## Depends on

- [Simple polygons](../polygons-and-triangulations/simple-polygons.md)

## Proof depends on

- [Simple polygons](../polygons-and-triangulations/simple-polygons.md)
- [Equilibrium stresses](../../../Geometry/discrete-geometry/part-04/rigidity-of-bar-joint-frameworks/is-equilibrium-stress.md)
- [Carpenter's rule theorem](carpenters-rule-theorem.md)

## Sources

- I. Streinu, "Pseudo-triangulations, rigidity and motion planning", *Discrete & Computational Geometry* 34(4) (2005), 587–635, [https://doi.org/10.1007/s00454-005-1184-0](https://doi.org/10.1007/s00454-005-1184-0) (rigidity of pointed pseudo-triangulations and pseudo-triangulation expansive mechanisms).
- G. Rote, F. Santos and I. Streinu, "Expansive motions and the polytope of pointed pseudo-triangulations", in *Discrete and Computational Geometry: The Goodman–Pollack Festschrift*, Algorithms and Combinatorics 25, Springer, 2003, 699–736, [https://doi.org/10.1007/978-3-642-55566-4_33](https://doi.org/10.1007/978-3-642-55566-4_33) (Lemma 2.1 and Proposition 2.3, which restate Streinu's theorems).
- I. Streinu, "A combinatorial approach to planar non-colliding robot arm motion planning", *Proceedings of the 41st IEEE Symposium on Foundations of Computer Science* (FOCS 2000), 443–453, [https://doi.org/10.1109/sfcs.2000.892132](https://doi.org/10.1109/sfcs.2000.892132) (conference version).
