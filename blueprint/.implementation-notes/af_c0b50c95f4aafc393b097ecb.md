# Implementation considerations

The mathematical statement follows the adopted public guide and its settled sources. The article is planned: no statement, proof or upstream credit is recorded.

## Library search

The scoped blueprint search was performed before adding these targets. The pinned Mathlib checkout was searched as source; its package has no Autoform library index, so no complete shared-library search is claimed. Formalization must repeat exact-result search with the final model definitions.

## Public source interfaces

- [feat(MathlibExt): Split homology and tensor transport across universes](https://github.com/facebookresearch/atlas-lean/pull/11620) at `63de56ebd7079d7a8360f9adf734d59809769af8`: published source, Native pending.
- [Cofree injective resolutions and Cartan–Eilenberg records](https://github.com/facebookresearch/atlas-lean/pull/24516) at `ade5e699baad550300efdcddbc551860b1225ec9`: published source, Native pending.

These records identify reusable source interfaces. They do not mark this article implemented or verified.

## Actual Main reuse

Main already owns MathlibExt.CategoryTheory.NativeDerivedBimoduleOperators.derivedTensorModules. This target is the K-flat model computation comparison for that derived tensor, not a second derived tensor constructor. 
