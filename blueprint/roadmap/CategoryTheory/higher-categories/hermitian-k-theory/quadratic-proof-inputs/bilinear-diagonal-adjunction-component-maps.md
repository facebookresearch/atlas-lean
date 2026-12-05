# Component maps of the bilinear diagonal adjunction

For a separately exact $B\colon(\mathcal C^{\mathrm{op}})^2\to\mathrm{Sp}$ on a small stable category, the cross effect of its diagonal is $B(x,y)\oplus B(y,x)$. Under that identification, the unit of $\Delta^*\dashv B_{(-)}$ is the first-summand inclusion and the counit of $B_{(-)}\dashv\Delta^*$ is its projection, naturally in $B,x,y$. These adjunctions use ordinary bilinear functors.

## Proof sketch

Expand $B(x\oplus y, x\oplus y)$ into four bilinear blocks and split off the two diagonal blocks. Track the units and counits from the diagonal/direct-sum adjunction and bi-reduction. Their surviving mixed block is the indicated inclusion/projection. This is the source computation used for the free-orbit semiadditivity criterion.

## Depends on

- [Symmetric bilinear spectrum-valued functors](../quadratic-structures/symmetric-bilinear-functor.md)
- [The cross effect of a reduced functor](../quadratic-structures/quadratic-cross-effect.md)

## Proof depends on

- [The bilinear–quadratic diagonal adjunction](../quadratic-structures/bilinear-quadratic-diagonal-adjunction.md)
- [The diagonal and direct-sum adjunctions](stable-diagonal-direct-sum-adjunction.md)

## Expansion

1. Polarize the unsymmetrized diagonal by expanding the direct sum into four bilinear terms. The two mixed summands yield the cross effect; calculate the unit and counit by the inclusion and projection of the first mixed summand, respectively.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2 — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Remark 1.1.18 and the proofs of Propositions 7.4.8/7.4.11, pp. 14 and 166–167.
