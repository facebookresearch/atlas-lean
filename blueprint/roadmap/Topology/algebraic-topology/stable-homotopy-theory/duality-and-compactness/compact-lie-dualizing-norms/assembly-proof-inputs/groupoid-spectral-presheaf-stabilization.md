# Groupoid spectral presheaves and stabilization

For every U-small Kan complex S, pointwise stabilization gives an equivalence Sp(Fun(S,Spaces_U))≃Fun(S,Sp_U). The suspension-spectrum functor corresponds to pointwise Sigma-infinity-plus, and Omega-infinity corresponds to pointwise Omega-infinity. Consequently restriction along pointwise suspension spectrum gives Fun^L(Fun(S,Sp_U),Sp_U)≃Fun^L(Fun(S,Spaces_U),Sp_U). All functor categories and transformations are infinity-categorical.

## Proof sketch

A spectrum object is a tower of pointed objects with equivalences to the loops of its successor. Pointed objects, limits and loop objects in Fun(S,Spaces_U) are pointwise, so commuting the diagram shape S with the spectrum-object shape gives the first equivalence. The target Sp_U is stable and presentable; HA 1.4.4.5 gives the full colimit-functor equivalence. These are precisely the stabilization and restriction used in the published NS I.4.1(iv) proof. This is a groupoid-domain specialization, distinct from the existing stable-domain exact spectral-presheaf theorem.

## Depends on

- [Spectra parametrized by a space](../../../spectral-structures-and-cohomology/stable-duality-and-transfer/parametrized-spectra.md)
- [Small-site presheaf infinity-categories are presentable](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presheaves-and-ind-completions/infinity-presheaf-category-is-presentable.md)
- [Suspension spectra](../../../suspension-spectra.md)
- [The category of spectra](../../../spectra.md)

## Proof depends on

- [Colimits in functor infinity-categories are pointwise](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)
- [Spectrum objects of a presentable ∞-category](../../../../../../CategoryTheory/higher-categories/stable-infinity-categories/spectrum-objects.md)
- [Pointed objects of an infinity-category](../../../../../../CategoryTheory/higher-categories/stable-infinity-categories/pointed-completion.md)

## Expansion

Construct the comparison between the chosen symmetric-spectrum localization and the stable presentable spectrum infinity-category, together with the coherent functor-category and derived Kan-extension models. Construct the spectrum-object and pointed-functor comparison by currying the full loop-tower diagram, the selected symmetric-spectrum comparison, and the full stabilization universal property.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(iv) proof, first colimit-functor equivalence, author p29.
- Jacob Lurie, Higher Algebra, 18 September 2017 — [checked edition](https://www.math.ias.edu/~lurie/papers/HA.pdf), Propositions 1.4.2.22 and 1.4.4.4, pp147 and 156–157; Corollary 1.4.4.5 and proof, p157.
