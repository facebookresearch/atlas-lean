# The adjunction of an exact pro-extension

For exact f:C→D between small stable categories, its cofiltered-limit extension Pro(f):Pro(C)→Pro(D) has a left adjoint g. Opposite to this adjunction, Ind(f^op) is the filtered extension and its right adjoint is restriction along f on the exact spectral presheaf descriptions Ind(D^op)≃Fun_ex(D,Sp) and Ind(C^op)≃Fun_ex(C,Sp). In particular g is exact.

## Proof sketch

Restriction along exact f takes exact presheaves to exact presheaves. For an Ind-presentation X=colim_i c_i, mapping out of Ind(f^op)(X) is lim_i of the mapping spectra from f(c_i). Yoneda identifies these with the values of the restricted target presheaf, hence with maps out of X to that restriction. This is the entire adjunction, natural in both variables. Take opposites; the left adjoint preserves finite colimits and is exact in stable categories.

## Depends on

- [The pro-completion of a small stable category](stable-pro-completion.md)
- [The exact Ind-embedding of an arbitrary small stable category](generic-stable-ind-exact-embedding.md)
- [The filtered Ind universal property](../../../accessible-and-presentable-categories/infinity-categories/accessibility-and-ind-categories/presheaves-and-ind-completions/ind-filtered-colimit-universal-property.md)

## Proof depends on

- [The spectral Yoneda embedding](../../stable-infinity-categories/stable-spectral-yoneda.md)

## Expansion

1. Preserve original stable/spectral native model, action and Grothendieck/frontier debt.
2. Generic stable Ind, spectrum objects and U/V size.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. The pro-completion adjunction in the proof of Lemma1.4.1, p.27.
