# The sign-shifted pairing left adjoint

For hermitian(C,Q) and Poincaré(E,Ψ), precomposition with j:(C,Q[−σ])→Pair(C,Q) gives Map_Catp(Pair(C,Q),(E,Ψ))≃Map_Cath((C,Q[−σ]),(E,Ψ)). Equivalently(C,Q)↦Pair(C,Q[σ]) is left adjoint to Cat_p→Cat_h. The sign-shifted form transformation is part of the adjunction.

## Proof sketch

Work in the Poincare internal functor category Fun_ex(Pair(C,Q),(E,Ψ)). Precomposition with p embeds Fun_ex(C^op,E) fully faithfully, with right adjoint restriction along i. Its form restriction vanishes by the pairing Kan extension, and its orthogonal is the same image, so it is a Lagrangian. Identify the quotient with Fun_ex(C,E) using the target duality. Pairing recognition and q_!Q_pair=Q compute the quotient form as Nat(Q[−σ],g^*Ψ). Apply the categorical Thom equivalence to obtain the full mapping-space adjunction, including its sign-shifted transformation.

## Depends on

- [The pairing right adjoint to forgetting Poincare structure](pairing-forgetful-right-adjunction.md)
- [Sign shifts used by the pairing adjunctions](pairing-sign-shift-quadratic-functors.md)
- [Pairing projections, kernels and adjoints](pairing-projections-kernels-adjoints.md)
- [The quadratic Kan extension along the pairing projection](pairing-projection-quadratic-kan-extension.md)
- [Recognition by a Lagrangian pairing construction](lagrangian-pairing-recognition.md)
- [The Poincaré category of exact functors](../grothendieck-witt-delooping/poincare-exact-functor-category.md)

## Proof depends on

- [Lagrangian subcategories and metabolic Poincaré ∞-categories](lagrangian-subcategory.md)

## Expansion

1. Construct the actual source-native coherent categories and functors and prove the stated comparison; preserve all generic infinity-category, spectrum-model and raw quotient assumptions.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Proposition7.3.20 with full proof, equation195 andRemark7.3.21, pp162–164.
