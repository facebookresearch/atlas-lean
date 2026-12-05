# Compact symmetric-object inversion preserves the colimit universal property

Let C be compactly generated and presentably symmetric monoidal, with tensor preserving compact objects. Let X∈C be compact and suppose the cyclic permutation on X^⊗n is homotopic to the identity for some n≥2. Let C[X^(-1)] be its universal presentable symmetric monoidal inversion. For any collection K of indexing simplicial sets containing all filtered ones, and symmetric monoidal D with K-colimits preserved separately by tensor, restriction gives a fully faithful map Fun^(⊗,K)(C[X^(-1)],D)^≃→Fun^(⊗,K)(C,D)^≃. Its image consists exactly of functors sending X to an invertible object.

## Proof sketch

For filtered colimits identify the inversion as Ind(C^ω[X^(-1)]) using the tensor-by-X telescopes of compact objects and of presentable categories. For an additional shape I, use the inverse-tensor tower model: each object is a filtered colimit of X^(-n)⊗Σ^∞ of its nth tower component. Preservation on those components implies preservation on the full diagram.

## Depends on

- [Presentably symmetric monoidal infinity-category](../derived-morita-theory/monoidal-categories-and-algebras/presentably-symmetric-monoidal-infinity-category.md)
- [Colimit in an infinity-category](../../../higher-categories/infinity-category-theory/limits-and-kan-extensions/infinity-colimit.md)
- [Kappa-compact object in an infinity-category](../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-compact-object.md)
- [Ind-completion of a small infinity-category](../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/ind-completion.md)

## Proof depends on

- [Ind from compact generators](../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presheaves-and-ind-completions/ind-compact-generation-equivalence.md)

## Expansion

- Expand the symmetric-object tensor-inversion telescope, its finite-colimit-preserving compact form, and the Ind/tower comparison from Robalo Proposition 2.19 and Corollary 2.22 with the cited HTT compact-colimit results. These are the local original proof inputs of the stated universal property.

## Sources

- Tom Bachmann and Marc Hoyois, Norms in motivic homotopy theory, Astérisque 425 (2021), DOI 10.24033/ast.1147; locators in the [author copy dated 28 May 2020](https://hoyois.app.uni-regensburg.de/papers/norms.pdf), Lemma 4.1, pp. 19–20, complete compact telescope and inverse-tower proof.
