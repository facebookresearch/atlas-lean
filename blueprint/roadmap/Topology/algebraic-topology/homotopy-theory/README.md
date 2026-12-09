# Classical Examples

The examples below compare the Hawaiian earring with the countable wedge and illustrate the use of cones, suspensions, and the fundamental group. For the main reading routes, see [Algebraic Topology](../README.md).

## Contents

- [Cones and suspensions](cones-and-suspensions/README.md)
- [Fundamental group of the circle](homotopy-groups-of-spheres/README.md)
- [Stable equivalence: a map of sequential spectra inducing isomorphisms on all homotopy groups π_k, k ∈ Z](stable-equivalence-spectra.md)

## Related topics

For background, see [paths and path homotopies](../path-homotopy/README.md), [contractibility and local contractibility](../contractible-spaces/README.md), [higher homotopy groups](../higher-homotopy/README.md), [the fundamental groupoid](../fundamental-group/fundamental-groupoid.md), and [Eilenberg–MacLane spaces](../higher-homotopy/is-eilenberg-maclane-space.md).

For related material, see [Bing's house with two rooms](../contractible-spaces/bing-s-house-with-two-rooms/README.md), [coverings of the Hawaiian earring](../hawaiian-earring-coverings/README.md), [adapting families of maps to open covers](../maps-subordinate-to-open-covers/README.md), and [Adams' theorem on spheres that are H-spaces](../sphere-calculations/h-space-sphere-iff.md).

## Sources

- For the covering-space example linked above, see [the standing hypotheses for the classical universal-cover construction](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/Completed/UniversalCovers/README.md#standing-hypotheses-and-basepoint-policy).

## CW complexes and fibrations

See [CW complexes](../cellular-methods/cw-complex.md).
See [Cofibrations and homotopy extension](../cofibrations/cofibration.md).
See [A CW subcomplex is a cofibration](../cofibrations/cw-pair-cofibration.md).
See [Serre fibrations](../serre-fibrations/serre-fibration.md).

## The shrinking circles and the countable wedge

Attach countably many loops to one vertex as a [CW complex](../cellular-methods/cw-complex.md). The result is the wedge $W$: take a disjoint union of circles and identify their basepoints. A set is open in $W$ exactly when its trace on each circle is open. Thus a neighbourhood of the vertex may choose a small arc in each circle without containing any whole circle.

In the plane, let $H$ be the union of the circles with centres $(1/n,0)$ and radii $1/n$, for $n\geq 1$. They meet at the origin. In this *Hawaiian earring*, a set is a neighbourhood of the origin exactly when it contains all but finitely many circles and a neighbourhood of the origin in each remaining circle. Indeed, a ball of radius $r>0$ contains every circle with $2/n<r$; conversely, finitely many arc conditions can be met by one sufficiently small ball.

Consequently $H$ is compact: one member of an open cover contains the origin and all but finitely many circles, and the remaining circles are compact. In $W$, choose one point other than the vertex on each circle. Their set is closed because its complement has open trace on every circle. It is discrete because an open arc avoiding the vertex is open in $W$ and isolates the chosen point on its circle. This infinite closed discrete subspace is not compact (its singletons have no finite subcover), so $W$ is not compact. Thus $H$ and $W$ are not homeomorphic.

Sources: [Frédéric Paulin, *Topologie, analyse et calcul différentiel*, E.92, pp. 281–282; solution, pp. 295–296](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_analyseI.pdf#page=295); [Allen Hatcher, *Algebraic Topology*, Example 1.25, p. 49](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=58).

See [Serre fibrations](../serre-fibrations/README.md).
See [Cellular approximation theorem: every map of CW complexes is homotopic to a cellular map, by a homotopy that is stationary on any subcomplex on which the map is already cellular](../cellular-methods/cellular-approximation-theorem.md).
See [For a CW pair $(X, A)$ with $A$ contractible, the quotient map $X \to X/A$ is a homotopy equivalence](../cellular-methods/cw-collapse-contractible-subcomplex-homotopy-equivalence.md).
See [Quotient $X/A$ of a CW complex $X$ by a subcomplex $A$: a CW complex whose cells are the cells of $X - A$ together with one $0$-cell, the image of $A$](../cellular-methods/cw-quotient-by-subcomplex.md).
See [Subcomplex of a CW complex: a closed subspace that is a union of cells; a CW pair $(X, A)$](../cellular-methods/cw-subcomplex.md).
See [Homotopy of continuous maps](../homotopy.md).
See [The mapping cylinder $M_f$ of a map $f\colon X \to Y$ deformation retracts onto $Y$, by a retraction $r\colon M_f \to Y$ with $r \circ i = f$ for the inclusion $i\colon X \to M_f$](../cofibrations/mapping-cylinder-deformation-retracts-onto-target.md).
