# Left Kan extension through the pro-adjunction

Let $f\colon\mathcal C\to\mathcal D$ be exact between small stable $\infty$-categories. Use the pro-embeddings $i\colon\mathcal C\to\operatorname{Pro}(\mathcal C)$ and $j\colon\mathcal D\to\operatorname{Pro}(\mathcal D)$ and the adjunction $g\dashv\operatorname{Pro}(f)$. For a reduced functor $R\colon\mathcal C^{\mathrm{op}}\to\mathrm{Sp}$, write $\widetilde R=i_!R$. The canonical equivalence is

$$f_!R\simeq\widetilde R\circ g^{\mathrm{op}}\circ j^{\mathrm{op}},$$

where the left Kan extensions are along the opposite functors, in a surrounding universe in which they are defined.

## Proof sketch

Full faithfulness of $j$ identifies $j^*j_!$ with the identity. Composition of left Kan extensions gives $j_!f_!R\simeq\operatorname{Pro}(f)_!i_!R$. Since $\operatorname{Pro}(f)^{\mathrm{op}}$ is left adjoint to $g^{\mathrm{op}}$, its left Kan extension acts by restriction along $g^{\mathrm{op}}$: the adjunct is a terminal object in the relevant comma category. Restricting along $j^{\mathrm{op}}$ gives the formula.

## Depends on

- [The adjunction of an exact pro-extension](exact-functor-pro-extension-adjunction.md)
- [The pro-completion of a small stable category](stable-pro-completion.md)
- [Space-valued presheaves on a small infinity-category](../../infinity-category-theory/yoneda-and-presheaves/infinity-presheaf-category.md)

## Proof depends on

- [The spectral Yoneda embedding](../../stable-infinity-categories/stable-spectral-yoneda.md)

## Expansion

1. Orient the pro-adjunction on opposite categories and compute the terminal comma object from its counit.
2. Compare the composite Kan extensions with restriction along the opposite left adjoint.
3. Identify the restriction along the two pro-embeddings. For bounded coefficient models, establish the size of the presentation diagrams and existence of the needed colimits before specializing the formula.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Proof of Lemma 1.4.1, p. 27.
