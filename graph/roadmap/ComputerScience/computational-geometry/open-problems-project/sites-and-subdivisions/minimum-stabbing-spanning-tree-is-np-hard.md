# Minimum stabbing spanning tree is NP-hard

Given a finite set $P$ of points in the plane with rational coordinates and an integer $k$, deciding whether $P$ has a spanning tree of stabbing number at most $k$, that is, whether $\operatorname{St\text{-}Tre}(P) \le k$, is NP-hard (Fekete, Lübbecke and Meijer). The [stabbing numbers](stabbing-number-of-a-geometric-spanning-tree.md) count every edge a line meets, at an interior point or at an endpoint. The hard instances have many collinear points.

## Depends on

- [Stabbing number of a geometric spanning tree](stabbing-number-of-a-geometric-spanning-tree.md)

## Proof depends on

The source's proof is a reduction from 3SAT built from point gadgets (Fekete, Lübbecke and Meijer, Section 3.3); no page of the graph states it yet.

## Remarks

The source's claims beyond the statement above. TOPP 20 asks: "What is the complexity of computing a spanning tree of a planar point set $P$ having minimum stabbing number?" (Statement), with status "Solved, October 2003: the problem is NP-complete." (Status/Conjectures). It records that "it remains open whether any of these problems have constant-factor approximations" and that "In the worst case, any set of $n$ points in the plane has a spanning tree of stabbing number $O(\sqrt n)$ and this bound is tight. An $O(\sqrt n)$-approximation follows from this result." (Partial and Related Results). The authors write that "for spanning trees the proofs are analogous, and we only give a sketch of the proof" (Section 3) and that "The vertex sets constructed in our hardness proofs make critical use of the collinearity of vertices" (Section 1); "Our proofs rely on a strong degeneracy of the vertex set, and it would be interesting to see a proof for vertices in general position" (Section 6). See also [Minimum axis-parallel stabbing spanning tree is NP-hard](minimum-axis-parallel-stabbing-spanning-tree-is-np-hard.md).

## Sources

- S. P. Fekete, M. E. Lübbecke and H. Meijer, "Minimizing the stabbing number of matchings, trees, and triangulations", *Discrete & Computational Geometry* 40 (2008), 595–621, doi:[10.1007/s00454-008-9114-6](https://doi.org/10.1007/s00454-008-9114-6); author version arXiv:cs/0310034v3, <https://arxiv.org/abs/cs/0310034v3>, whose numbering is used here: Corollary 9 ("It is NP-hard to determine $\operatorname{St\text{-}Tre}(P)$", by perturbing the construction of Theorem 8 so that only axis-parallel lines are critical) and Sections 1 and 6.
- [The Open Problems Project, problem 20](https://topp.openproblem.net/p20), source file `Problems/P.000020` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Status/Conjectures and Partial and Related Results.
