# Minimum axis-parallel stabbing spanning tree is NP-hard

Given a finite set $P$ of points in the plane with rational coordinates and an integer $k$, deciding whether $P$ has a spanning tree of axis-parallel stabbing number at most $k$, that is, whether $\operatorname{St\text{-}Tre}_2(P) \le k$, is NP-hard (Fekete, Lübbecke and Meijer). The [stabbing numbers](stabbing-number-of-a-geometric-spanning-tree.md) count every edge a line meets, at an interior point or at an endpoint. The hard instances have many collinear points.

## Depends on

- [Stabbing number of a geometric spanning tree](stabbing-number-of-a-geometric-spanning-tree.md)

## Proof depends on

The source's proof is a reduction from 3SAT built from point gadgets (Fekete, Lübbecke and Meijer, Section 3.3); no page of the graph states it yet.

## Remarks

The source's claims beyond the statement above. Fekete, Lübbecke and Meijer "prove that finding a spanning tree of minimum axis-parallel stabbing number is an NP-hard problem" and "sketch NP-hardness proofs for minimum axis-parallel or general crossing number" (Section 1). The authors write that "for spanning trees the proofs are analogous, and we only give a sketch of the proof" (Section 3) and that "The vertex sets constructed in our hardness proofs make critical use of the collinearity of vertices" (Section 1); "Our proofs rely on a strong degeneracy of the vertex set, and it would be interesting to see a proof for vertices in general position" (Section 6). See also [Minimum stabbing spanning tree is NP-hard](minimum-stabbing-spanning-tree-is-np-hard.md).

## Sources

- S. P. Fekete, M. E. Lübbecke and H. Meijer, "Minimizing the stabbing number of matchings, trees, and triangulations", *Discrete & Computational Geometry* 40 (2008), 595–621, doi:[10.1007/s00454-008-9114-6](https://doi.org/10.1007/s00454-008-9114-6); author version arXiv:cs/0310034v3, <https://arxiv.org/abs/cs/0310034v3>, whose numbering is used here: Theorem 8 ("It is NP-hard to determine $\operatorname{St\text{-}Tre}_2(P)$") and Sections 1 and 6.
- [The Open Problems Project, problem 20](https://topp.openproblem.net/p20), source file `Problems/P.000020` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Status/Conjectures and Partial and Related Results.
