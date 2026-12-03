# Face correspondence under triangle expansion

Let $G$ be a finite loopless multigraph that has a perfect matching, with labelled edges, parallel edges keeping separate labels, and let $v$ be a vertex of degree three, with incident edges $e_i = vu_i$ ($1 \le i \le 3$); the $u_i$ need not be distinct. Replace $v$ by a triangle on new vertices $t_1, t_2, t_3$, reattach $e_i$ to $t_iu_i$ with its label, and let $f_i$ be the new triangle edge opposite $t_i$. Call the result $G'$ and put $T = \{t_1, t_2, t_3\}$. For a multigraph $H$, let $P(H) \subseteq \mathbb R^{E(H)}$ be the convex hull of the indicator vectors of its perfect matchings, and for $y \in \mathbb R^{E(G')}$ let $y(\delta(T))$ be the sum of the coordinates of the edges with exactly one end in $T$. Then

$$Q_T = \{y \in P(G') : y(\delta(T)) = 1\}$$

is a face of $P(G')$, and the map that keeps the coordinate of every old edge and sets $y_{f_i} = x_{e_i}$ ($1 \le i \le 3$) is an affine isomorphism of $P(G)$ onto $Q_T$, whose inverse is restriction to the old edges. If $x \in P(G)$ has every coordinate equal to $1/3$, so does its image, and for every $x \in P(G)$ the isomorphism maps the minimal face at $x$ onto the minimal face at its image.

## Remarks

In the source (OpenAI), a graph is finite, undirected and loopless, and parallel edges are distinguished both as coordinates and as choices in a matching (Section 1); the minimal face at $x$ is the smallest face of $P(G)$ containing $x$ (Section 1.2). The statement is Lemma 5.1, with the construction of Section 5.1, and repeated expansions from three parallel edges give a two-dimensional minimal face for every order (Section 5.2, Proposition 5.2).

The source is an unrefereed preprint; an unproved Lean challenge statement (a comparator) states a variant of these results, for some labelling of the three edges (cited at 3344da59991ed94f9ba711217b29c1d760badfa6, in the openai/math repository).

## Depends on

- [Edges incident to a vertex in an endpoint-map multigraph](../../graph-families-and-operations/finite-multigraphs/incident.md), with distinct endpoints for each edge. The perfect-matching polytope is the convex hull of the indicators of labelled edge subsets that have exactly one incident edge per vertex.
- [Cut of a vertex set](../../graph-families-and-operations/finite-multigraphs/cut.md); its mass is the sum of its edge coordinates.
- Multigraph triangle replacement and convex extreme subsets.

## Proof outline

Prove these prerequisites in that order; separate the coordinate restriction identities from minimal-face transport.

- Perfect-matching bijection for the active cut, cut mass at least one for every matching, and transport of minimal faces through this face.

## Sources

- OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope*, unrefereed preprint dated 23 September 2026, [main.pdf](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf): Section 1 (graphs and the perfect-matching polytope), Section 1.2 (minimal faces), Section 5.1 (the triangle expansion and Lemma 5.1) and Section 5.2 (Proposition 5.2).
