# Point induction preserves compact spectra

For any U-small Kan complex S, point s and compact W in Sp_U, s!W is compact in the whole infinity-category C_S. In particular I_s=s!S is compact when S denotes the sphere spectrum. The fibers I_s(t) need not be finite spectra.

## Proof sketch

Evaluation at s preserves filtered colimits since they are pointwise. The point-induction adjunction identifies Map_C_S(s!W,colim_i X_i) with Map_Sp_U(W,colim_i X_i(s)); compactness of W gives the filtered-colimit comparison. For the sphere case use the actual sphere compactness theorem in Sp_U. This is the explicit compactness argument in NS I.4.1(i).

## Depends on

- [Point-induced spectral local systems](point-induced-spectral-local-system.md)
- [Kappa-compact object in an infinity-category](../../../../../../CategoryTheory/accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/kappa-compact-object.md)
- [Sphere Spectrum](../../../../../not-yet-classified/stable-spectra-infinity-source/sphere-spectrum.md)

## Proof depends on

- [Colimits in functor infinity-categories are pointwise](../../../../../../CategoryTheory/higher-categories/infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)
- [Finite spectra are the compact spectra](../../finite-spectrum-compactness.md)

## Expansion

Construct the comparison between the chosen symmetric-spectrum localization and the stable presentable spectrum infinity-category, together with the coherent functor-category and derived Kan-extension models. Prove the sphere compactness application through the canonical finite-spectrum compactness result and its selected-model comparisons.

## Sources

- Thomas Nikolaus and Peter Scholze, On topological cyclic homology, Acta Mathematica 221 (2018), 203–409 — [checked edition](https://doi.org/10.4310/ACTA.2018.v221.n2.a1), Theorem I.4.1(i), compactness proof, author p28.
