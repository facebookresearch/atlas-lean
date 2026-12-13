# Fold-and-cut theorem

Any finite plane graph with straight edges can be folded flat so that exactly the points of the graph, and nothing else, are mapped to one line; one complete straight cut along that line then removes exactly the graph, leaving the regions it bounds as separate pieces.

**Theorem (Demaine, Demaine and Lubiw, 2000).** A *cut graph* is a finite plane graph $G$ in $\mathbb{R}^2$ whose edges are straight and of positive length, each a segment, a ray or a line (with two, one or zero vertices), any two closed edges meeting at most in a common vertex; isolated vertices are allowed. Let $|G| \subset \mathbb{R}^2$ be the union of its vertices and edges. A *flat folding of the plane* is a local flat folding $f : \mathbb{R}^2 \to \mathbb{R}^2$ of a crease pattern on $\mathbb{R}^2$ that is locally finite (every bounded set meets only finitely many creases), together with an uncrossed layering, as in the linked definition of flat foldings. Then for every cut graph $G$ there are a flat folding $f$ of the plane and a line $\ell$ such that

$$
f^{-1}(\ell) = |G| \quad \text{and} \quad f(\mathbb{R}^2 \setminus |G|) \subset H,
$$

where $H$ is one of the two open half-planes bounded by $\ell$. Consequently, removing the points on $\ell$ from the folded state and unfolding (a *mathematical cut*) removes exactly the set $|G|$, and the pieces left are the connected components of $\mathbb{R}^2 \setminus |G|$.

An edge need not separate two different pieces: a dangling segment or an isolated vertex is removed, but the component of $\mathbb{R}^2 \setminus |G|$ around it remains one piece. For a bounded sheet $Q$ containing $|G|$, restricting $f$ to $Q$ gives a flat folding of $Q$ with finitely many creases in which cutting along $\ell$ removes exactly $|G|$. The source proves more, namely foldings that put prescribed faces above or below $\ell$ whenever no circular corridor arises; the version here uses the side assignment with all faces on one side, which the source's Theorem 1 covers without restriction.

## Expansion

The crease pattern is built from the straight skeleton of $G$: shrinking every face of $G$ by moving its edges inward at unit speed, splitting a face when it pinches and treating vertices of degree zero or one as zero-length edges, traces a plane graph in which every face contains exactly one edge of $G$ and every skeleton edge bisects the two edges of $G$ in its incident faces. Folding along skeleton edges brings the edges of $G$ into alignment locally; to make the pattern flat-foldable, the construction adds perpendicular creases, traced from skeleton vertices perpendicular to edges of $G$ and continued across skeleton faces, which may spiral but meet every bounded region only finitely often.

The regions between consecutive perpendiculars, called corridors, are linear or circular. A mountain–valley assignment is chosen on the edges of $G$, the skeleton and the perpendiculars, and the folded state is described corridor by corridor, showing that every edge of $G$ maps into a common line $\ell$ and no other point does. With all faces assigned to the same side the circular-corridor complication does not arise, which gives the statement for every cut graph.

Key unstated prerequisites needed before this node is ready for formalization:

- The straight skeleton of a plane graph, with special treatment of vertices of degree zero and one
- Flat foldings of locally finite crease patterns and uncrossed layerings
- Mountain–valley assignments and the corridor structure of perpendicular creases

## Depends on

- [Flat foldings of crease patterns](flat-foldings-of-crease-patterns.md)

## Proof depends on

- [Flat foldings of crease patterns](flat-foldings-of-crease-patterns.md)

## Sources

- E. D. Demaine, M. L. Demaine and A. Lubiw, "Folding and cutting paper", *Discrete and Computational Geometry* (JCDCG '98), Lecture Notes in Computer Science 1763, Springer, 2000, 104–118, [https://doi.org/10.1007/978-3-540-46515-7_9](https://doi.org/10.1007/978-3-540-46515-7_9) (Section 3, Theorem 1 and Corollary 1; Section 4, the straight skeleton, perpendiculars and spirals).
