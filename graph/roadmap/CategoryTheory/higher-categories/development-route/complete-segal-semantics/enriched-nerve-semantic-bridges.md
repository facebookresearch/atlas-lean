# Coherent nerves and semantic comparisons

The coherent nerve and rigidification form a Quillen equivalence between the Bergner model structure on small simplicial categories and the Joyal model structure on simplicial sets. For simplicial categories with Kan mapping spaces, the coherent nerve is a quasicategory, and the derived comparison identifies mapping spaces and homotopy categories. Categorical equivalences of quasicategories induce equivalences of maximal Kan cores and remain equivalences after forming functor quasicategories. Cosmological biequivalences between quasicategories, complete Segal spaces, Segal categories and naturally marked simplicial sets preserve and reflect adjointness in their homotopy 2-categories. An adjunction in a quasi-category-enriched category extends to a homotopy-coherent adjunction, with a contractible space of extensions after fixing its counit or its left adjoint.

## Depends on

- [The hom object as an endpoint fibre](hom-objects-and-parallel-cells/endpoint-hom-fibre.md)
- [Precomposition and postcomposition on Segal mapping spaces](hom-objects-and-parallel-cells/mapping-space-whiskering.md)
- [Homotopy bicategories of complete two-fold Segal objects](homotopy-bicategory.md)
- [The maximal core represents derived maps out of constant diagrams](mapping-spaces-from-constant-diagrams.md)
- [Functors from a Kan complex into the core of a quasicategory](functors-from-kan-complexes-to-quasicategory-cores.md)
- [Actual adjunctions and walking-adjunction comparisons](adjunction-walking-comparison.md)
- [Higher functor objects, evaluation and maximal cores](functor-objects-cores.md)
- [Simplicial categories and coherent nerve presentations](../../../../Topology/simplicial-homotopy-theory/development-route/simplicial-category-presentations.md)
- [Enriched categories and full functor mapping objects](../../../enriched-categories/development-route/enriched-functor-mapping.md)
- [Simplicial set](../../../../Topology/simplicial-homotopy-theory/simplicial-set.md)
- [Kan complex](../../../../Topology/simplicial-homotopy-theory/kan-complex.md)
- [Quasicategory](../../../../Topology/simplicial-homotopy-theory/quasi-category.md)
- [Quillen equivalence](../../../../Topology/homotopical-algebra/quillen-equivalences-and-their-recognition/is-quillen-equivalence.md)
- [Simplicial enrichment of an ordinary category](../../../enriched-categories/simplicial-enrichment-of-an-ordinary-category/statement.md)
- [Simplicial nerve functor](../../../../Topology/not-yet-classified/nerve-basic/simplicial-nerve-functor.md)
- [Categorical weak equivalence](../../../../Topology/not-yet-classified/quasicategorical-models/categorical-weak-equivalence.md)
- [Simplicial internal Hom](../../../../Topology/simplicial-homotopy-theory/simplicial-derived-models/mapping.md)
- [Precomposition on simplicial internal Homs](../../../../Topology/not-yet-classified/quasicategorical-models/precomposition.md)
- [Equivalence-edge core](../../../../Topology/not-yet-classified/quasicategorical-models/core-subcomplex.md)
- [Core map](../../../../Topology/not-yet-classified/quasicategorical-models/core-map.md)
- [Segal and complete Segal-space presentations](../../../../Topology/simplicial-homotopy-theory/development-route/complete-segal-presentations.md)
- [Marked simplicial sets](../../../../Topology/simplicial-homotopy-theory/marked-simplicial-sets/marked.md)
- [Adjunction in a bicategory](../bicategorical-prerequisites/adjunctions.md)

## Proof depends on

- [Gluing compatible faces of a rigidified inner horn](../../../../Topology/not-yet-classified/horn-gluing/exists-desc.md)
- [Extension of simplicial functors from a rigidified inner horn](../../../../Topology/not-yet-classified/horn-basic/exists-extension.md)
- [Vertices of the simplicial nerve](../../../../Topology/not-yet-classified/nerve-basic/vertex-equiv.md)
- [The counit of a Quillen equivalence at a fibrant object](../../../../Topology/homotopical-algebra/quillen-equivalences-and-their-recognition/weak-equivalence-counit.md)
- [Quasicategory cores, equivalences and lifting](../../../../Topology/simplicial-homotopy-theory/development-route/quasicategory-core-equivalences.md)
- [The core of a quasicategory is Kan](../../../../Topology/simplicial-homotopy-theory/quasicategorical-models/quasicategory-core-kan.md)
- [Diagram model structures and realization](../../../../Topology/homotopical-algebra/model-category-development/diagram-models-realization.md)
- [Strictness of the bicategory of quasicategories](../../constructions-of-bicategories/strictness-of-the-bicategory-of-quasicategories/statement.md)

## Expansion

1. The Quillen adjunction from the Joyal model to the Bergner model, with rigidification as left adjoint and coherent nerve as right adjoint. For every simplicial set $S$ and small simplicial category $A$ with Kan mapping spaces, a simplicial functor from the rigidification of $S$ to $A$ is a Dwyer–Kan equivalence exactly when its adjunct from $S$ to the coherent nerve of $A$ is a categorical equivalence.
2. For each pair of objects of such an $A$, a weak homotopy equivalence between the derived mapping space in its coherent nerve and the corresponding mapping simplicial set of $A$, compatible with identities and composition on path components.
3. For a categorical equivalence $u:X\to Y$ of quasicategories, the induced equivalence of homotopy categories and weak homotopy equivalence of maximal Kan cores.
4. For the same $u$, the categorical equivalences of functor quasicategories $Z^Y\to Z^X$ by precomposition for every quasicategory $Z$, and $X^K\to Y^K$ by postcomposition for every simplicial set $K$. Here exponents denote simplicial internal Homs.
5. Rectification of functors from a small simplicial set to the coherent nerve of bifibrant objects in a combinatorial simplicial model category: the categorical equivalence with the nerve of bifibrant enriched diagrams, with the prescribed size bounds and a Dwyer–Kan equivalence from the rigidification of the source to the small simplicial indexing category.

## References

- Jacob Lurie, [*Higher Topos Theory*](https://www.math.ias.edu/~lurie/papers/HTT.pdf), Princeton University Press, 2009, Proposition 1.1.5.10, Theorem 1.1.5.13, Definition 1.1.5.14, Propositions 1.2.5.3 and 1.2.7.3, Theorem 2.2.5.1, and Proposition 4.2.4.4.
- Emily Riehl and Dominic Verity, [*Infinity category theory from scratch*](https://higher-structures.math.cas.cz/api/files/issues/Vol4Iss1/RiehlVerity), Higher Structures 4(1) (2020), 115–167, Definition 3.6.2, Example 3.6.3, Proposition 3.6.4 and Theorem 3.6.6.
- Emily Riehl and Dominic Verity, [*Homotopy coherent adjunctions and the formal theory of monads*](https://emilyriehl.github.io/files/adjunctions.pdf), Advances in Mathematics 286 (2016), 802–888, Observation 4.3.2, Theorems 4.3.9 and 4.3.11, Remark 4.3.12, and Theorems 4.4.11 and 4.4.18.
