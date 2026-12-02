# Cellular approximation relative to a subcomplex

Let $A$ be a subcomplex of a CW complex $X$, and let $f:X\to Y$ be a continuous map to another CW complex. Suppose $f(A\cap X^{(r)})\subseteq Y^{(r)}$ for each $r\geq0$. There is a homotopy $H:X\times[0,1]\to Y$ from $f$ to a map $g$ such that

$$
g(X^{(r)})\subseteq Y^{(r)}\quad(r\geq0),\qquad H(a,t)=f(a)\quad(a\in A,\ 0\leq t\leq1).
$$

The cells and skeleta on both sides stay the ones we started with. A cellular map need not carry an open cell into a *single* cell. For example, a path between two vertices can be moved, fixing both ends, into the whole one-skeleton; this says neither that the new path runs along just one edge nor that the whole space retracts onto its one-skeleton.

## Proof sketch

Suppose the map is already cellular on the $(r-1)$-skeleton. On a characteristic $r$-disk outside $A$, the boundary now lands in $Y^{(r-1)}$. The disk image is compact and hence lies in a finite subcomplex of $Y$ (Hatcher, Proposition A.1). We want to remove from that image every open cell of dimension greater than $r$, without changing the boundary map.

Work downwards through the dimensions of that finite subcomplex. For a highest-dimensional cell of dimension $k>r$, dimension counting on the **original continuous image** would be invalid: even an interval can fill a square. The disk-deformation lemma of Hatcher (Lemma 4.10) lets us change the disk map, fixing the part outside the open $k$-cell, so that over a small open patch in that cell its image lies in finitely many piecewise linear pieces of dimension at most $r$. Some point of the patch is then missed. Radially pushing the punctured characteristic $k$-disk to its boundary removes this cell; the push fixes its boundary, so descends through the attaching map. It does not introduce another $k$-cell. After finitely many such removals the disk maps into $Y^{(r)}$. In degree zero one can simply move each free vertex along a path to a target vertex.

Do this on the $r$-cells at once: their boundaries stay fixed, and cells in $A$ are left untouched. The weak topology assembles the homotopies. Prescribe the stationary track $H(a,t)=f(a)$ on **all** of $A$ during this stage. The homotopy extension property of the subcomplex $A\cup X^{(r)}$ extends the resulting homotopy over $X$. Run successive stages on intervals of lengths $1/2,1/4,1/8,\ldots$. On every closed source cell the map stops changing after its dimension has been treated. Continuity at the limiting time follows cell by cell from the weak topology (product with the compact interval preserves the defining quotient). No uniform dimension bound or local finiteness is required.

## Expansion

Two inputs concern a single compact disk, not the whole source: the compact-subcomplex theorem bounds its image by finitely many target cells, and the relative disk-deformation lemma produces a missed point in each cell of too high a dimension. Homotopy extension and the quotient-product continuity test then assemble the local deformations without changing the chosen subcomplex.

## Depends on

- [CW complexes](../cw-complex.md)

## Proof depends on

- [A CW subcomplex is a cofibration](../cw-pair-cofibration.md)
- [A quotient map times the identity on a locally compact space](../../../not-yet-classified/quotient-product/prod-map-left.md)

## Sources

- Frédéric Paulin, [*Topologie algébrique élémentaire*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=152), ENS M1, 2009–10, §6.1, Théorème 6.7, pp.152–153 (statement and reference).
- Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=358), §4.1, Theorem 4.8 and Lemma 4.10, printed pp.349–351 (relative cellular approximation and the disk deformation).
- Allen Hatcher, [*Algebraic Topology*, Appendix, Proposition A.1, p. 520](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=529) (a compact subspace lies in a finite subcomplex).
