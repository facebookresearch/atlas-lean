# Mapping spectra in a stable arrow category

The category Ar(C)=Fun([1],C) is stable, with finite universal diagrams computed pointwise. For f:x→y and g:x′→y′ its mapping spectrum is $Map_{C}^{Sp}$(x,x′)×_{$Map_{C}^{Sp}$(x,y′)}$Map_{C}^{Sp}$(y,y′), using postcomposition by g and precomposition by f. The pullback retains the homotopy making the square commute.

## Proof sketch

A natural transformation of arrows is the two component maps and their coherent commutativity homotopy; this is the corresponding mapping-space pullback. Apply the same formula after suspending the target arrow in each degree. Pointwise stability promotes the formula to the mapping-spectrum equivalence, including its loop structure.

## Depends on

- [Stable Infinity Category](../../../../Topology/not-yet-classified/stable-infinity-category-models/stable-infinity-category.md)
- [The mapping spectrum of a stable ∞-category](../../stable-infinity-categories/mapping-spectrum.md)
- [Colimits in functor infinity-categories are pointwise](../../infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Expansion

1. Express the mapping space between two arrows as component maps with their homotopy of composites.
2. Compare suspension of the source with the same pullback and identify the resulting mapping spectra.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. The arrow mapping calculation in Remark 2.4.2 and Lemma 2.4.8, pp. 41–43.
