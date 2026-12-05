# The adjunction of an exact pro-extension

For exact f:C→D between small stable categories, its cofiltered-limit extension Pro(f):Pro(C)→Pro(D) has a left adjoint g. Opposite to this adjunction, Ind($f^{\mathrm{op}}$) is the filtered extension and its right adjoint is restriction along f on the exact spectral presheaf descriptions Ind($D^{\mathrm{op}}$)≃$Fun_{\mathrm{ex}}$(D,Sp) and Ind($C^{\mathrm{op}}$)≃$Fun_{\mathrm{ex}}$(C,Sp). In particular g is exact.

## Proof sketch

Restriction along exact f takes exact presheaves to exact presheaves. For an Ind-presentation X=$colim_{i}$ $c_{i}$, mapping out of Ind($f^{\mathrm{op}}$)(X) is $lim_{i}$ of the mapping spectra from f($c_{i}$). Yoneda identifies these with the values of the restricted target presheaf, hence with maps out of X to that restriction. This is the entire adjunction, natural in both variables. Take opposites; the left adjoint preserves finite colimits and is exact in stable categories.

## Depends on

- [The pro-completion of a small stable category](stable-pro-completion.md)
- [The exact Ind-embedding of an arbitrary small stable category](generic-stable-ind-exact-embedding.md)
- [The filtered Ind universal property](../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presheaves-and-ind-completions/ind-filtered-colimit-universal-property.md)

## Proof depends on

- [The spectral Yoneda embedding](../../stable-infinity-categories/stable-spectral-yoneda.md)

## Expansion

1. Identify restriction on left-exact presheaves after passing to opposites.
2. Use the filtered Ind presentations to construct the adjunction and verify its units on representables and filtered colimits.
3. Compare exactness.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. The pro-completion adjunction in the proof of Lemma 1.4.1, p. 27.
