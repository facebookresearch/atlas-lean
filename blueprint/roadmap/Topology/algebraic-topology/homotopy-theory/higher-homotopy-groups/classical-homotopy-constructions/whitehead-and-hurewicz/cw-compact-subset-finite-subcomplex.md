# Compact subsets of CW complexes lie in finite subcomplexes

Every compact subset of a CW complex is contained in a finite subcomplex. In particular a map or homotopy from a sphere, disk or compact cylinder has image in a finite subcomplex.

## Proof sketch

If a compact set C met infinitely many open cells, choose points xi in C lying in distinct cells. Their set S is closed by induction over the skeleta. If S intersected with the preceding skeleton is closed, its preimage under an attaching map is closed in the disk boundary. The preimage under the corresponding characteristic map adds at most one interior point, so it is closed in the disk. The quotient topology gives closedness in the next skeleton, and the CW weak topology gives closedness in X. The same argument applies to every subset of S. Thus S is discrete and, as a closed subset of C, compact, contradicting infinitude.

Therefore C lies in a finite union of open cells. Each such cell lies in a finite subcomplex, by induction on its dimension: its attaching map has compact image in the preceding skeleton, whose finitely many cells lie in a finite subcomplex by the induction hypothesis. Adjoin the cell and take the finite union of the resulting subcomplexes. This also proves closure-finiteness. A continuous map or homotopy from a sphere, disk or compact cylinder has compact image, giving the stated consequence.

## Depends on

- [CW complexes](../../../cw-complex.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Appendix Proposition A.1, complete skeletal closedness and finite-subcomplex proof, p520.
