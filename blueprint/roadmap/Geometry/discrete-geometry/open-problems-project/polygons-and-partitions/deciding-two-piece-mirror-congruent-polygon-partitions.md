# Deciding a perfect two-piece mirror partition

Given a simple polygon $P$ with $m$ vertices, the algorithm of El-Khechen, Fevens, Iacono and Rote decides in $O(m^3)$ time whether $P$ can be partitioned into two mirror-congruent polygonal pieces and, if so, finds a partition in the paper's implicit-output model. The pieces cover $P$ and have disjoint interiors. They are related by a reflection or a glide reflection, and the model allows the output polygons to be nonsimple.

The time bound does not claim that the entire split polyline can be listed explicitly in cubic time: its explicit complexity need not be bounded by the input vertex count. The result does not cover arbitrary orientation-preserving congruences or the problem of minimizing uncovered area.

## Depends on

- [Simple polygons](../../../../ComputerScience/computational-geometry/polygons-and-triangulations/simple-polygons.md): the hypothesis on the input polygon, not the output pieces.
- [Reflection](../../../euclidean-geometry/isometries-and-symmetry/classification-of-plane-isometries/is-reflection.md)
- [Glide reflection](../../../euclidean-geometry/isometries-and-symmetry/classification-of-plane-isometries/is-glide-reflection.md)

## Proof depends on

For a reflection-symmetric input, Section 2 handles the trivial partition by symmetry detection. For a nontrivial partition, Lemma 4 distinguishes a split polyline disjoint from its transformed image, one partly overlapping it, and the line-segment case. The search in Sections 3.3–3.4 uses congruence tests on boundary polylines and checks candidate cuts specified by points on the input boundary.

## Expansion

Specify the implicit representation of the cut and its validity conditions, then expand the boundary matching and recovery of the candidate boundary points before recording the decision and time bound.

## Sources

- Dania El-Khechen, Thomas Fevens, John Iacono and Günter Rote, [*Partitioning a Polygon into Two Mirror Congruent Pieces*](https://page.mi.fu-berlin.de/rote/Papers/pdf/Partitioning+a+polygon+into+two+mirror+congruent+pieces.pdf), CCCG 2008, pp. 131–134, Sections 1–2, Lemma 4 and Theorem 3.
