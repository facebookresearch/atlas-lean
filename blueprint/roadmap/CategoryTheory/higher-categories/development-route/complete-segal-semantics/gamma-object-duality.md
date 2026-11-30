# Minimal Γ-operations for object duality

For a fibrant special covariant finite-pointed-set diagram of complete Segal targets, extract the nullary unit and binary tensor correspondences used in object duality. Construct chosen operations from the actual specialness comparisons, and retain the paths, source/target witnesses and comparison cells needed to type both duality triangles.

## Depends on

- [Recursive hom objects and parallel cells](recursive-hom-objects.md)
- [Homotopy bicategories of complete two-fold Segal objects](homotopy-bicategory.md)
- [Enriched monoidal functors and Day convolution](../../../enriched-categories/development-route/enriched-day-monoidal.md)

## Expansion

1. Nullary unit and binary object-tensor correspondences, with the Γ variance fixed.
2. Tensoring evaluation and coevaluation with identities and all four realization witnesses.
3. The required unit, associativity and symmetry comparisons and both duality zigzags.
4. Witness and Segal-inverse choice invariance.
5. Height-one and height-two calculations with noninvertible input morphisms.
6. Contractibility of an input-lift fibre distinguished from a fixed-output operation space; higher substitution is a separate result.

## Complete duality boundary and homotopy-category comparison

For height N ≥ 1, fix an object x and retain a dual d, a chosen nullary unit witness u, binary witnesses p for (x, d) and q for (d, x), coevaluation c : u → p and evaluation e : q → u. Keep all eight outer binary-operation witnesses for (u, x), (p, x), (x, q), (x, u), (d, u), (d, p), (q, d) and (u, d). The four candidate tensor-with-identity arrows and their four distinct realization vertices remain part of the same dependent record.

Retain the chosen unit and associativity equivalences with their inverses and two-cell data. Both complete, consistently bracketed snake composites have specified invertible two-cells to the identities on x and d; they do not follow from the existence of c and e. At height zero the qualification is true without forming a negative-height hom object.

Compare existence of this complete record with duality in the symmetric monoidal homotopy category induced by the same covariant Γ object. Send each of the four realization vertices to its actual arrow class and both triangle two-cells to the snake equalities; construct the converse on the specified endpoints. The boundaries are evaluation d ⊗ x → u and coevaluation u → x ⊗ d. Match a right-dual convention explicitly, using the named braiding when the boundaries are exchanged.

## References

- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞, n)-category of cobordisms*](https://arxiv.org/abs/1509.08906v2), 2015, the n-fold Segal and symmetric monoidal constructions.
- Christopher Schommer-Pries, [*Dualizability in Low-Dimensional Higher Category Theory*](https://arxiv.org/abs/1308.3574v1), 2013.
- Jacob Lurie, [*On the Classification of Topological Field Theories*](https://arxiv.org/abs/0905.0465v1), 2009, the adjoint and dualizability conventions.
