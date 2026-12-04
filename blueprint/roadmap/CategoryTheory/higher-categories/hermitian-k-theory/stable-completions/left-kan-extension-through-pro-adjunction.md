# Left Kan extension through the pro-adjunction

Let f:C→D be exact, let i:C→Pro(C) and j:D→Pro(D), and let g⊣Pro(f) be the preceding adjunction. For R:C^op→Sp with pro-extension R_tilde=i_!R, there is a canonical equivalence f_!R≃R_tilde∘g^op∘j^op. It comes from the actual left Kan extensions along opposite functors, not a chosen comparison witness. Here C,D and the values of R are U-bounded, while Pro(C),Pro(D) live in V. Kan existence is computed through essentially U-small Ind/pro-presentation comma categories, or the terminal adjunction comma object; it does not assume Sp_U has V-small colimits. R remains arbitrary.

## Proof sketch

Full faithfulness of j identifies j^*j_! with the identity. Kan extension along a composite gives j_!f_!R≃Pro(f)_!i_!R. Since Pro(f)^op is left adjoint to g^op, its left Kan extension is restriction along g^op, by the terminal object of each adjunction comma category. Restrict back along j^op to get the formula. For i and j the essentially U-small filtered presentations compute their Kan extensions. For Pro(f)^op the terminal comma object is g^op(d) with the counit opposite to the original unit d→Pro(f)(g d), so no large colimit is required.

## Depends on

- [The adjunction of an exact pro-extension](exact-functor-pro-extension-adjunction.md)
- [The pro-completion of a small stable category](stable-pro-completion.md)
- [Space-valued presheaves on a small infinity-category](../../infinity-category-theory/yoneda-and-presheaves/infinity-presheaf-category.md)

## Proof depends on

- [The spectral Yoneda embedding](../../stable-infinity-categories/stable-spectral-yoneda.md)

## Expansion

1. Preserve original stable/spectral native model, action and Grothendieck/frontier debt.
2. Generic stable Ind, spectrum objects and U/V size.
3. Correct opposite adjunction and actual Kan existence/comma proof.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Proof of Lemma1.4.1, p.27.
