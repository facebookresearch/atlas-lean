# Root monodromy of the trefoil complement

The three roots of a cubic can return in a different order even when its coefficients return to their starting values. For the family $X^3+pX+q$ this gives an action of the trefoil group: the simple-root coefficient space retracts onto a sphere with that knot removed. A sheet can remember just one root or an entire ordering. These two choices have different symmetries.

## Expansion

- In the coordinates $z=p/3$, $w=iq/2$, the simple-root locus $U$ is the complement of $z^3=w^2$. Weighted radial normalisation retracts it strongly onto the radius-$\sqrt{2}$ sphere minus the trefoil $u\mapsto(u^2,u^3)$, $|u|=1$.
- For $A$ the ordered triples of distinct roots with sum zero and $B$ the coefficient pairs with one root marked, keeping the first entry gives a two-sheeted cover $A\to B$; forgetting the mark gives a three-sheeted cover $B\to U$, and the composite has six sheets.
- Removing the three collision lines from the complex plane of centred triples leaves $A$ path connected. The quotient spaces $B,U$ and the spaces of the tower restricted to the sphere complement are path connected as well.
- Starting with the roots $-1,0,1$, continuation around two coefficient loops interchanges the first two and the last two respectively. The transported action of the based trefoil group on the three sheets has image $S_3$.
- The two-sheeted map over the marked-root space and the six-sheeted map over the coefficient space are regular, with deck groups $C_2$ and $S_3$. The marked-root cover itself has trivial deck group and is not regular. These descriptions persist on the sphere complement.

## Depends on

- [Complement of a knot](knot-complement.md)
- [Based knot group](knot-group.md)
- [Symmetric group on the labels](../../../GroupTheory/automorphisms/automorphism-groups/symmetric-group.md)

## Proof depends on

- [Rouché's theorem on a disc](../../../Analysis/complex-analysis/cauchy-theory/rouch-s-theorem/rouche-closed-ball.md)
- [Based fundamental group under homotopy equivalence](../../not-yet-classified/fundamental-group-iso/mul-equiv-of-homotopy-equiv-at.md)

## Sources

- Frédéric Paulin, *Topologie algébrique élémentaire*, ENS 2009–10, [E.33, p. 59](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=59), [worked solution, pp. 64–66](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_topoalg.pdf#page=64).
- Frédéric Paulin, *Introduction topologique à la géométrie*, Orsay M1, 2025–26, [E.37, p. 73](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=73), [worked solution, pp. 93–95](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf#page=93). This is the same covering problem in a second course, not a second calculation of the knot group.
- Allen Hatcher, *Algebraic Topology*, §1.3, [lifting paths and homotopies, pp. 60–62](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=69), and [fibre actions and deck transformations, pp. 69–71](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=78).
- Tau Ceti Project, [*Geometric topology*, §4.7.4](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/GeometricTopology/README.md#L4439-L4447), for the connection with finite permutation representations of complement groups, not the cubic construction.
