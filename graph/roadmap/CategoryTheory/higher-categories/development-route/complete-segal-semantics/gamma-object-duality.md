# Minimal Γ-operations for object duality

For a fibrant special covariant finite-pointed-set diagram of complete Segal targets, extract the nullary unit and binary tensor correspondences used in object duality. Construct chosen operations from the actual specialness comparisons, and retain the paths, source/target witnesses and comparison cells needed to type both duality triangles.

## Depends on

- [Complete multi-fold Segal model structures](../../../../Topology/simplicial-homotopy-theory/development-route/multi-fold-segal-models.md)
- [Parallel cells with a fixed boundary](hom-objects-and-parallel-cells/parallel-cell-boundaries.md)
- [Identities and composition in a Segal direction](hom-objects-and-parallel-cells/segal-cell-composition.md)
- [Transport of hom objects along endpoint paths](hom-objects-and-parallel-cells/hom-endpoint-transport.md)
- [Homotopy bicategories of complete two-fold Segal objects](homotopy-bicategory.md)
- [Enriched monoidal functors and Day convolution](../../../enriched-categories/development-route/enriched-day-monoidal.md)
- [The nullary unit of a symmetric monoidal n-fold Segal space](duality-data/gamma-unit.md)
- [The binary tensor span for a one-fold Segal space](duality-data/gamma-tensor-span.md)
- [The homotopy category of an n-fold Segal space](duality-data/segal-homotopy-category.md)
- [Exact pairing in a monoidal category](../../../monoidal-categories/additive-rigid-and-fusion-categories/exact-pairings-of-objects/statement.md)
- [Object dualizability in the homotopy category](duality-data/homotopy-dualizability.md)

## Proof depends on

- [Dual pairs in a monoidal bicategory](duality-data/bicategorical-dual-pair.md)
- [Existence of a bicategorical dual pair](duality-data/dual-pair-existence.md)

## Expansion

Calaque–Scheimbauer give the unit for a symmetric monoidal $n$-fold Segal space (Example 3.10). Their binary span in Example 3.8 is for a symmetric monoidal **one-fold** Segal space. Pstrągowski's Definition 3.3 gives the two bracketed composites with $L=d$ and $R=x$. Proposition 3.6 starts with a monoidal bicategory and fixes $d$, the left member of the pair.

The comparison still needs a construction on the original Γ diagram. In particular, how are the four realization vertices obtained with the eight outer witnesses in the same record? How do changes of Segal inverses affect this construction? These are separate from the existence of the two cusp isomorphisms in a given monoidal bicategory.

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

- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://doi.org/10.2140/agt.2019.19.533), *Algebraic & Geometric Topology* 19 (2019), 533–655. [Published version](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf#page=34): Definitions 3.1 and 3.3, Remarks 3.2, 3.4–3.5 (pp. 566–567) and Examples 3.8 and 3.10 (pp. 568–569).
- Christopher Schommer-Pries, [*Dualizability in Low-Dimensional Higher Category Theory*](https://doi.org/10.1090/conm/613/12237), *Contemporary Mathematics* 613 (2014), 111–176. Locators in the [author's lecture notes, arXiv:1308.3574v1](https://arxiv.org/pdf/1308.3574v1#page=18): Definition 6.1 (pp. 18–19) for duality of one-morphisms in a 2-category and §7.1 (p. 21) for object duality in the homotopy category of a symmetric monoidal Segal $n$-category.
- Jacob Lurie, [*On the Classification of Topological Field Theories*](https://doi.org/10.4310/CDM.2008.v2008.n1.a3), *Current Developments in Mathematics* 2008, 129–280. [Published chapter](https://www.intlpress.com/site/pub/files/_fulltext/journals/cdm/2008/2008/0001/CDM-2008-2008-0001-a003.pdf): Definitions 2.3.1 and 2.3.5 and Remark 2.3.2 (pp. 179–180), Definition 2.3.16 and Example 2.3.18 (p. 185).
- Piotr Pstrągowski, [*On dualizable objects in monoidal bicategories*](https://tac.mta.ca/tac/volumes/38/9/38-09.pdf#page=8), *Theory and Applications of Categories* 38 (2022), 257–310. Published version: Definitions 3.1 and 3.3 and Proposition 3.6 (pp. 264–265).
