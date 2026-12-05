# Duality-preserving hermitian functors

Let $(\mathcal C,Q)$ and $(\mathcal C',Q')$ be nondegenerate hermitian $\infty$-categories. An exact functor $f\colon\mathcal C\to\mathcal C'$ and a transformation $\eta\colon Q\to f^*Q'$ induce $\beta_\eta\colon B_Q\to(f\times f)^*B_{Q'}$ and, by stable Yoneda, $\tau_\eta\colon fD_Q\to D_{Q'}f^{\mathrm{op}}$. The hermitian functor $(f,\eta)$ is duality preserving if $\tau_\eta$ is an equivalence. The non-full subcategory $\mathrm{Cat}^{\mathrm p}_\infty\subset\mathrm{Cat}^{\mathrm h}_\infty$ has the Poincaré $\infty$-categories as its objects and the duality-preserving functors between them as its morphisms.

## Construction

Left Kan extension of a represented presheaf along f remains represented by the image of its representing object. Apply the resulting natural-transformation equivalence to β_η. This produces τ_η; its invertibility is the definition of duality preservation.

## Depends on

- [Hermitian infinity-categories](hermitian-infinity-category.md)
- [The duality represented by a nondegenerate bilinear functor](represented-bilinear-duality.md)
- [Perfect symmetric bilinear functors](perfect-symmetric-bilinear-functor.md)

## Proof depends on

- [The spectral Yoneda embedding](../../stable-infinity-categories/stable-spectral-yoneda.md)
- [Exact Kan extension of quadratic and bilinear structures](../stable-completions/quadratic-left-kan-extension.md)

## Expansion

1. Compare a represented presheaf with its left Kan extension along an exact functor.
2. Identify the adjoint mate of the bilinear transformation with the duality map.
3. Compute composition of the mates and the subcategory on perfect forms.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Lemma 1.2.4, Definitions 1.2.5, 1.2.7 and 1.2.8, pp. 19–20.
