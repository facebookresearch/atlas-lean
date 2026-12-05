# Hilbert's third problem: the Dehn invariant

There are two tetrahedra in $\mathbb{R}^3$ with congruent bases and equal heights, hence of equal volume, that are neither equidecomposable nor equicomplementable: they cannot be cut into finitely many polyhedra that are congruent in pairs, and this stays impossible after congruent polyhedra are added to both. An example is the pair $\operatorname{conv}\{0, e_1, e_2, e_3\}$ and $\operatorname{conv}\{0, e_1, e_2, e_2 + e_3\}$.

This is what Hilbert asked for. Euclid's theorem that pyramids of equal height are to each other as their bases was proved by the method of exhaustion, and Hilbert asked for a proof that no argument by cutting and pasting can replace it, by specifying two tetrahedra of equal bases and equal altitudes that can in no way be split up into congruent tetrahedra and that cannot be combined with congruent tetrahedra to form polyhedra that can be so split (Problem 3, p. 449). Dehn solved the problem within the year, and the printed lecture records this in a footnote.

## Idea

In the plane, polygons of equal area can always be cut into finitely many triangles that are congruent in pairs, so area can be defined without limits. Dehn showed that volume is different by finding a second quantity, besides volume, that survives cutting and pasting. The Dehn invariant of a polyhedron is the sum over its edges of (length) $\otimes$ (dihedral angle), an element of $\mathbb{R} \otimes_{\mathbb{Z}} \mathbb{R}/2\pi\mathbb{Z}$, in which a term with angle $\pi$ or $2\pi$ is zero. When a polyhedron is cut, the lengths along an old edge add up, the angles around a new edge inside a face add up to $\pi$ and those around a new interior edge to $2\pi$, so the invariant of the whole is the sum of the invariants of the pieces. A cube has all dihedral angles equal to $\pi/2$ and invariant $0$. A regular tetrahedron has dihedral angle $\arccos(1/3)$, which is not a rational multiple of $\pi$, so its invariant is not $0$, and it cannot be cut and reassembled into a cube. Sydler proved in 1965 that volume and the Dehn invariant together decide scissors congruence in $\mathbb{R}^3$.

## Statements

- [Tetrahedra of equal base and height that are not scissors congruent](tetrahedra-of-equal-base-and-height.md)
- [A regular tetrahedron and a cube are not scissors congruent](regular-tetrahedron-and-cube.md): the best known case
- [Scissors congruence of polyhedra](scissors-congruence-of-polyhedra.md): the two relations in the statements
- [The dihedral angle of the regular tetrahedron is not a rational multiple of π](arccos-one-third-div-pi-irrational.md): the arithmetic fact that the statements below take as a hypothesis
- [Dehn group](dehn-group.md): where the invariant takes its values
- [Edge of a polyhedron](edge.md): an edge as a length and a dihedral angle
- [Dehn invariant](dehn-invariant.md): the invariant of a list of edges
- [Dihedral angle of the regular tetrahedron](tetrahedral-angle.md): the number $\arccos(1/3)$
- [Edge list of a cube](cube-edges.md): twelve edges with angle $\pi/2$
- [Edge list of the regular tetrahedron](tetrahedron-edges.md): six edges with angle $\arccos(1/3)$
- [Dehn invariant of the empty edge list](dehn-invariant-nil.md): used in the computations
- [The Dehn invariant splits off the first edge](dehn-invariant-cons.md): used in the computations
- [Additivity of the Dehn invariant under concatenation](dehn-invariant-append.md): used in the computations
- [Dehn invariant of a repeated edge](dehn-invariant-replicate.md): used in the computations
- [A $\mathbb{Q}$-linear functional separating $\alpha$ from $\pi$](exists-linear-map-of-irrational.md): used to show that an edge term is not zero
- [Nonvanishing of an edge term in the Dehn group](tmul-ne-zero-of-irrational.md): an edge whose angle is not a rational multiple of $\pi$ contributes a nonzero term
- [The Dehn invariant of the cube is zero](dehn-invariant-cube-edges.md): one half of the comparison
- [Nonzero Dehn invariant of the regular tetrahedron, conditional on irrationality](dehn-invariant-tetrahedron-edges-ne-zero.md): the other half
- [Conditionally, the cube and the regular tetrahedron have different Dehn invariants](dehn-invariant-cube-ne-dehn-invariant-te.md): the comparison for edge lists

## In Mathlib

- [Niven's theorem on rational values of the cosine at rational multiples of $\pi$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/Niven.lean#L107 "niven")
- [The volume of a simplex is its height times the volume of the opposite face, divided by the dimension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Geometry/Euclidean/Volume/Basic.lean#L40 "Affine.Simplex.volume_eq")

## Sources

- D. Hilbert, *Mathematical problems* (Paris, 1900), translated by M. W. Newson, Bull. Amer. Math. Soc. 8 (1902), 437–479, Problem 3, p. 449. <https://doi.org/10.1090/S0002-9904-1902-00923-3>
- M. Dehn, *Ueber den Rauminhalt*, Math. Ann. 55 (1901), 465–478 (read in the scan of the volume).
- J.-P. Sydler, *Conditions nécessaires et suffisantes pour l'équivalence des polyèdres de l'espace euclidien à trois dimensions*, Comment. Math. Helv. 40 (1965), 43–80.
- V. G. Boltianskii, *Hilbert's Third Problem*, V. H. Winston and Sons, 1978.
- M. Aigner and G. M. Ziegler, *Proofs from THE BOOK*, 6th ed., Springer, 2018, chapter "Hilbert's third problem: decomposing polyhedra".
