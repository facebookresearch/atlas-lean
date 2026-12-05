# The exact Ind-embedding of an arbitrary small stable category

Fix universes $U\subset V$ and a $U$-small stable $\infty$-category $\mathcal C$. Its filtered Ind-completion with $U$-small presheaf values, viewed in $V$, is equivalent to $\operatorname{Fun}_{\mathrm{ex}}(\mathcal C^{\mathrm{op}},\mathrm{Sp}_U)$. Under this equivalence the Ind-embedding is spectral Yoneda. The completion is stable, has $U$-small limits and colimits computed pointwise in the spectral presheaf description, and the embedding preserves finite limits and colimits.

## Proof sketch

HTT Corollary 5.3.5.4 identifies the filtered Ind-completion of $\mathcal C$ with the left-exact space-valued presheaves; *Higher Algebra* Corollary 1.4.2.23 identifies these with exact spectral presheaves. Spectral Yoneda gives the corresponding lift of the representables. Limits and colimits of $U$-small diagrams of spectral presheaves are pointwise. They preserve exactness of the values, because limits commute with limits and finite limits of spectra are finite colimits. *Higher Algebra* Proposition 1.1.3.6 gives the stability of the Ind-completion and the exactness of its original Yoneda inclusion.

## Depends on

- [Ind-objects as left-exact presheaves](ind-left-exact-presheaf-description.md)
- [Stable presheaves in spaces and spectra](stable-spectral-presheaf-description.md)
- [Ind-completion of a small infinity-category](../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/ind-completion.md)

## Proof depends on

- [Limits and colimits in functor infinity-categories are pointwise](../../infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)
- [Spectral colimits commute with finite exact limits](spectral-colimits-finite-exactness.md)
- [The spectral Yoneda embedding](../../stable-infinity-categories/stable-spectral-yoneda.md)
- [Exactness of stable mapping spectra](../../stable-infinity-categories/mapping-spectrum-exactness.md)

## Expansion

1. Construct the two presheaf equivalences for a U-small stable category and identify the image of spectral Yoneda.
2. Prove pointwise limits and colimits stay exact at U-small size.
3. Verify exactness of the inclusion of the original category without changing its objects.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Stable Yoneda discussion in Definition 1.2.2 p. 18 and pro-completion use in Lemma 1.4.1 p. 27.
- Jacob Lurie, *Higher Algebra*, author edition of 18 September 2017 — [source edition](https://www.math.ias.edu/~lurie/papers/HA.pdf), Propositions 1.1.3.1 and 1.1.3.6, pp. 30 and 32–33; Corollary 1.4.2.23, p. 147.
- Jacob Lurie, *Higher Topos Theory*, Annals of Mathematics Studies 170, Princeton University Press (2009), corrected author edition of 2 August 2012 — [source edition](https://www.math.ias.edu/~lurie/papers/HTT2012.pdf), Proposition 5.1.2.2 (pointwise colimits, and dually limits), Corollary 5.3.5.4 and Proposition 5.3.5.14.
