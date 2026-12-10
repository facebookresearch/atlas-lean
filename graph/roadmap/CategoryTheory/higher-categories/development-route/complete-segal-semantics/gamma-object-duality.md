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

Retain the chosen unit and associativity equivalences with their inverses and two-cell data. Both complete, consistently bracketed snake composites have specified invertible two-cells to the identities on x and d. At height zero, duality in the symmetric monoidal groupoidal target means tensor invertibility; the zero-depth convention for full dualizability is a separate predicate.

Compare existence of this complete record with duality in the symmetric monoidal homotopy category induced by the same covariant Γ object. Send the realization vertices to their arrow classes and the triangle two-cells to the snake equalities. The boundaries are evaluation d ⊗ x → u and coevaluation u → x ⊗ d. In Lurie's Definition 2.3.1, x is a right dual of d in this orientation. A reversed orientation uses the specified braiding and its inverse.

## References

- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://doi.org/10.2140/agt.2019.19.533), *Algebraic & Geometric Topology* 19 (2019), 533–655, Definitions 3.1–3.3 and Examples 3.8 and 3.10; [published PDF](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf).
- Christopher Schommer-Pries, [*Dualizability in Low-Dimensional Higher Category Theory*](https://doi.org/10.1090/conm/613/12237), *Contemporary Mathematics* 613 (2014), 111–176, Definition 6.1 and Section 7.1; [author version](https://arxiv.org/abs/1308.3574).
- Jacob Lurie, [*On the Classification of Topological Field Theories*](https://doi.org/10.4310/CDM.2008.v2008.n1.a3), *Current Developments in Mathematics* 2008, 129–280, Definitions 2.3.1 and 2.3.5 and Example 2.3.18; [published chapter](https://www.intlpress.com/site/pub/files/_fulltext/journals/cdm/2008/2008/0001/CDM-2008-2008-0001-a003.pdf).
