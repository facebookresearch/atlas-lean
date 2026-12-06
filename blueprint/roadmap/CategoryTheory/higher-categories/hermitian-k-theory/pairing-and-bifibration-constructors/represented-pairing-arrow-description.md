# Represented correspondences as arrow pullbacks

If b is right-representable by d:B→A, so b(x,y)≃Map_A(x,d(y)), then Pair(A,B,b)≃Ar(A)×_A B along the arrow target and d. For arbitrary b, with y↦b(−,y) in Psh(A), Pair(A,B,b)≃A×_Psh(A)Ar(Psh(A))×_Psh(A)B, using Yoneda on the source and b on the target. The two presheaf projections have the indicated source/target variance.

## Proof sketch

Right-unstraightening the represented presheaf gives A_/d(y). Assemble these slices in y. For arbitrary b first apply Yoneda, where its presheaf is tautologically represented, then restrict the arrow source to the image of A.

## Depends on

- [Pairing bifibrations of correspondences](correspondence-pairing-bifibration.md)
- [Mapping spaces in a pairing category](pairing-mapping-space-pullback.md)
- [Adjunction of infinity-categories](../../infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/infinity-adjunction.md)

## Expansion

1. Construct the actual source-native coherent categories and functors and prove the stated comparison; preserve all generic infinity-category, spectrum-model and raw quotient assumptions.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Definitions7.1.4 and Remark7.1.5, pp143–144.
