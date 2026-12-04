# The compact-generator Wirthmuller criterion

In F01, suppose C,D have compatible triangulations, L,F,R and L# are exact, C is generated as a localizing subcategory by a compact detecting set G, ω_K is an isomorphism for every K∈G, and R preserves coproducts. Then ω is an isomorphism on all C. It suffices for the coproduct hypothesis that D have compact detectors K for which F(K) is compact.

## Proof sketch

The induction projection isomorphism is already part of F01; it is not assumed as a consequence of the future Wirthmuller theorem. Exactness of the three functors and L# is an explicit hypothesis of this selected criterion. In the equivariant application that exactness must be established by the selected stable/model comparison, rather than hidden behind the observation about exact adjoints. R preserves coproducts by F05 under the stated detector condition; L# preserves them because both tensor with d and the left adjoint L do. F06 extends ω's generator isomorphisms. The revised FHM Theorem8.1 first extends the induction projection in its broader presentation; the selected specialization starts with that global isomorphism and makes no blanket dualizability assumption.

## Depends on

- [The closed-monoidal Wirthmuller comparison data](wirthmuller-context-data.md)
- [The canonical shifted-adjunction comparison map](wirthmuller-adjunction-comparison-map.md)
- [Compact detection in an additive category](compactly-detected-additive-category.md)
- [Supplied triangulated data for the FHM comparison](../../../../Topology/algebraic-topology/homotopy-theory/equivariant-homotopy-theory/compact-lie-foundations/universe-duality-support/source-model-interfaces/fhm-triangulated-model-data.md)

## Proof depends on

- [Compact generators and coproducts under an adjunction](compact-adjoint-coproduct-criterion.md)
- [Extending an isomorphism from a localizing generating set](exact-natural-transformation-isomorphism-locus.md)

## Sources

- H. Fausk, P. Hu and J. P. May, Isomorphisms between left and right adjoints, Theory and Applications of Categories 11, no. 4 (2003), 107–131, revised 21 May 2003 — [checked source](https://tac.mta.ca/tac/volumes/11/4/11-04.pdf), Theorem8.1, p.126, revised statement/footnote of21May2003; Lemma7.1 pp.124–125.

## Expansion

- Precise generic triangulated and exact-functor carriers for FHM: Represent chosen integer shifts and their additive shift functors; Represent the distinguished-triangle data of CategoryTheory.Pretriangulated; Represent the separate octahedron property CategoryTheory.IsTriangulated; Represent the shift-compatible triangle-preserving functor predicate CategoryTheory.Functor.IsTriangulated; Extract/check the actual new credit set and registry dependencies before any publication; current metadata reads are type evidence only.
