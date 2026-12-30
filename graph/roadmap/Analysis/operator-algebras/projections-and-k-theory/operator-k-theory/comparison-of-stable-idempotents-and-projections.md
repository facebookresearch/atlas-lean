# Comparing stable idempotents and projections

Let $A$ be a possibly nonunital complex C-star algebra. Compare the
monoid $V(A)$ of algebraic idempotent classes with the monoid of finite
matrix projections $p=p^*=p^2$ modulo Murray–von Neumann equivalence.
For projections $p$ of size $n$ and $q$ of size $m$, the latter relation
uses a matrix $v\in M_{m,n}(A)$ with $v^*v=p$ and $vv^*=q$.

The comparison sought is an isomorphism sending the projection class of
$p$ to its idempotent class $[p]$, with equality also characterised by
homotopy after zero padding. A homotopy here is a norm-continuous path
of projections in one common finite corner. Each corner carries its
C-star matrix norm.

## Depends on

- [Stable idempotent classes](stable-idempotent-classes.md).
- [Block addition of stable idempotent classes](block-addition-of-stable-idempotent-classes.md).
- [Finite matrix projections](../finite-matrix-star-projections/matrix-projection.md).
- [Rectangular Murray–von Neumann equivalence](../finite-matrix-star-projections/murray-von-neumann-equivalent.md).
- [Monoid of finite projection classes](../the-commutative-monoid-of-finite-projection-clas/projection-v.md).
- [Finite-matrix zero padding](../../matrices-over-c-star-algebras/padding/zero-extend-star-alg-hom.md).
- [Compact stabilization](cstar-tensor-products.md).
- [Relative operator K0](relative-operator-k-zero.md).
- [The induced map on relative operator K0](map-on-relative-operator-k-zero.md).
- [The projection Grothendieck group](../the-grothendieck-group-of-finite-projection-clas/projection-k00.md).

## Proof depends on

- [Idempotents and projections in a nonunital C-star algebra](../../commutative-algebras-and-constructions/unitization/exists-is-star-projection-is-conj-unitiz.md).
- [Projection equivalence along a path](../homotopy/murray-von-neumann-equivalent-of-path.md).
- [Compatibility of positive-size padding](../../../normed-groups-and-fields/direct-limit/positive-stage-directed-system.md).
- [Isometry of zero padding](../../matrices-over-c-star-algebras/padding/zero-extend-star-alg-hom-isometry.md).
- [Approximation of projections in finite stages](../exists-stage-projection-near.md).
- [Equivalence of close projections](../homotopy/murray-von-neumann-equivalent-of-norm-su.md).
- [Projection equivalence at a later stage](../exists-later-stage-murray-von-neumann-eq.md).
- [Matrix unitization map](../../commutative-algebras-and-constructions/unitization/matrix-unitization-map.md).

## Expansion

Check sources for four separate comparisons: the two monoids, the stable
homotopy criterion, passage to compact stabilization and, for unital $A$,
the identification of $K_0(A)$ with the projection Grothendieck group.
Identity and composition for the [maps on relative K0](map-on-relative-operator-k-zero.md)
are separate functoriality targets.

## Sources

- Bruce Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press, 1998, 5.1.1–5.1.2, for the finite corners and $V(A)$ ([source inventory](../../../../../sources/functional-analysis-operator-k-foundations.md#relative-k0-scope)).
- The finite projection monoid and its relation are `CStarKTheory.ProjectionV` and `CStarKTheory.MatrixProjection.MurrayVonNeumannEquivalent`.
