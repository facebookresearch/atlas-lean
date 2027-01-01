# Picard cores, group completion and connective spectra

For a symmetric monoidal higher category C, construct the full subspace Pic(C) of its maximal groupoidal core on tensor-invertible objects. Tensor products, the unit and symmetry preserve this subspace, and its monoid of components is a group. Retain the induced grouplike symmetric monoidal structure and its covariant finite-pointed-set presentation.

Use a reduced Γ-space model P of this Picard core, with its specified weak comparison and P(0⁺)=*. Match Segal's variance: the covariant indexing category Fin_* is denoted Γᵒᵖ in Schwede. Prolong P to pointed simplicial sets by the stated coend and diagonal construction. The associated spectrum has terms P(Sᵏ); for a very special P it is a connective Ω-spectrum, with Ω∞ spectrum ≃ P(1⁺). Preserve the comparisons under strong symmetric monoidal functors and under the chosen presentation changes.

Pic(C) is already grouplike, so group completion of this core is equivalent to itself. Group completion of the entire monoidal object core is a separate construction and is not in general the subspace of tensor-invertible objects. Tensor invertibility also differs from full dualizability.

## Depends on

- [The maximal core represents derived maps out of constant diagrams](mapping-spaces-from-constant-diagrams.md)
- [The maximal core preserves equivalences and products](maximal-core-preserves-equivalences-and-products.md)
- [Minimal Γ-operations for object duality](gamma-object-duality.md)
- [All-arity operations of a special Γ diagram](gamma-operation-spans.md)
- [Truncation and extension of symmetric monoidal Segal spaces](gamma-truncation-extension.md)
- [Strong symmetric monoidal functors of complete Segal models](gamma-strong-functors.md)
- [Connected-component subcomplexes of a simplicial set](../../../../Topology/not-yet-classified/connected-components/component.md)
- [Coends of set-valued bifunctors](../../../examples-of-categories/the-category-of-sets/coends-of-set-valued-bifunctors/statement.md)
- [The diagonal of a bisimplicial object](../../../../Topology/not-yet-classified/diagonal/diagonal-functor.md)
- [The smash product of pointed simplicial sets](../../../../Topology/algebraic-topology/stable-homotopy-theory/smash-product-of-pointed-simplicial-sets.md)
- [Simplicial spheres](../../../../Topology/not-yet-classified/power/sphere.md)
- [The pointed simplicial loop-space functor](../../../../Topology/not-yet-classified/suspension/loops.md)
- [Stable models for general T-spectra](../../../../Topology/homotopical-algebra/model-category-development/stable-spectrum-models.md)
- [Derived mapping objects and stable invariants](../../../../Topology/homotopical-algebra/model-category-development/derived-mappings.md)
- [Closed symmetric monoidal stable structure](../../../../Topology/homotopical-algebra/model-category-development/stable-monoidal-structure.md)

## Proof depends on

- [The coproduct decomposition into connected components](../../../../Topology/not-yet-classified/connected-components/is-colimit-cofan.md)
- [Connected components of a coproduct of connected simplicial sets](../../../../Topology/not-yet-classified/is-colimit-map-cocone-of-is-colimit-of-c.md)
- [Kan fibrations to constant simplicial sets](../../../../Topology/not-yet-classified/fibration-to-constant/fibration-to-constant.md)
- [Fibre membership over a constant simplicial set](../../../../Topology/simplicial-homotopy-theory/simplicial-sets/mem-fiber-const-obj-iff.md)
- [The diagonal of a constant outer simplicial object](../../../../Topology/not-yet-classified/diagonal/diagonal-const-iso.md)
- [The empty smash power](../../../../Topology/not-yet-classified/power/smash-pow-unit-iso.md)
- [Concatenation of smash powers](../../../../Topology/not-yet-classified/power/smash-pow-append-iso.md)
- [The simplicial suspension–loop adjunction](../../../../Topology/not-yet-classified/suspension/suspension-loop-adjunction.md)
- [Completion preserves special Γ diagrams](gamma-completion.md), for a presentation change by Segal completion, not group completion

## Expansion

1. Equivalence invariance of tensor invertibility and the Kan property of the full subspace on the invertible vertices.
2. Specialness of the restricted covariant finite-pointed-set diagram, its symmetric monoidal operations in all arities including the nullary unit, and the group of components of the Picard core.
3. The reduced Γ-space comparison and the agreement of the prolongation with $P$ on finite pointed sets.
4. The natural bonding maps $S^1 \wedge P(S^k) \to P(S^{k+1})$ and their loop adjoints for every integer $k \ge 0$, where $S^k$ is the pointed simplicial $k$-sphere and $\wedge$ denotes the smash product.
5. The very-special Ω-spectrum criterion, connectivity and the comparison of the infinite loop space with $P(1^+)$, where $1^+$ has one nonbasepoint.
6. The group-completion equivalence for the Picard core, distinct from group completion of the whole object core.
7. Naturality under strong symmetric monoidal functors and compatibility with the chosen presentation comparisons, including the simplicial and topological models.

## References

- Jacob Lurie, [*On the Classification of Topological Field Theories*](https://www.intlpress.com/site/pub/files/_fulltext/journals/cdm/2008/2008/0001/CDM-2008-2008-0001-a003.pdf), Current Developments in Mathematics 2008, 129–280, [DOI:10.4310/CDM.2008.v2008.n1.a3](https://doi.org/10.4310/CDM.2008.v2008.n1.a3). Example 2.3.18, p. 185, and Example 2.4.15, p. 189, for Picard ∞-groupoids and grouplike E∞ spaces/infinite loop spaces.
- Stefan Schwede, [*Stable homotopical algebra and Γ-spaces*](https://www.math.uni-bonn.de/people/schwede/Gamma.pdf), Mathematical Proceedings of the Cambridge Philosophical Society 126 (1999), 329–356, §1, pp. 330–332, for variance, reduction, prolongation, the associated connective spectrum and the very-special Ω-spectrum criterion; Theorem 1.5, p. 335, for the stable Γ-space model and fibrancy; Theorem B1 for the simplicial/topological Quillen comparison. §1 identifies Segal Proposition 1.4 and Bousfield–Friedlander Theorems 4.2 and 5.8 as the primary recognition results.
- Damien Calaque and Claudia Scheimbauer, [*A note on the (∞,n)-category of cobordisms*](https://msp.org/agt/2019/19-2/agt-v19-n2-p01-p.pdf), Algebraic & Geometric Topology 19 (2019), 533–655, [DOI:10.2140/agt.2019.19.533](https://doi.org/10.2140/agt.2019.19.533). §2.4.1–§2.4.2 and Example 3.9 for groupoidal truncation and symmetric monoidal presentation compatibility.
