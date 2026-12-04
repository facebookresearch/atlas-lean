# Perfect duality on finite-complex face diagrams

Let K be a finite simplicial complex and I_K its poset of nonempty faces ordered by reverse inclusion. If (C,Q) is Poincaré, both its tensor and cotensor by I_K are Poincaré. The statement includes the actual evaluation map to the double dual, not only an abstract isomorphism of the two underlying objects.

## Proof sketch

It suffices to check the tensor evaluation on cofree generators, by strong finiteness. Restrict a face generator to its simplex. Duality sends the constant diagram on an n-simplex to Σ^nD(x) supported on its top face; dualizing again returns the constant x. The evaluation on the top face is invertible because the relevant finite n-cube is bicartesian. Reduce general faces by the compatible Kan-extension comparisons. Finite hermitian ambidexterity transfers the conclusion to the cotensor.

## Depends on

- [Poincare infinity-categories](../poincare-infinity-category.md)
- [Ambidexterity for strongly finite hermitian diagrams](strongly-finite-hermitian-ambidexterity.md)
- [Strongly finite infinity-categories](../stable-completions/strongly-finite-infinity-category.md)
- [The duality represented by a nondegenerate bilinear functor](../duality-and-forms/represented-bilinear-duality.md)

## Proof depends on

- [The spectral Yoneda embedding](../../stable-infinity-categories/stable-spectral-yoneda.md)

## Expansion

1. Preserve original stable/spectral native model, action and Grothendieck/frontier debt.
2. Cofree Kan/twisted-arrow/natural-transformation finite envelope proof inputs.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Proposition 6.6.1 with proof, pp. 139–140.
