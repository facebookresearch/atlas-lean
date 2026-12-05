# The Poincaré category of exact functors

For Poincaré $(\mathcal C,Q)$ and $(\mathcal D,\Phi)$ the exact-functor category is Poincaré with form $f\mapsto\operatorname{Nat}(Q,\Phi\circ f^{\mathrm{op}})$, bilinear part $(f,g)\mapsto\operatorname{Nat}(B_Q,(f,g)^*B_\Phi)$ and represented duality $g\mapsto D_\Phi\circ g^{\mathrm{op}}\circ D_Q^{\mathrm{op}}$. Here $\operatorname{Nat}$ is the mapping spectrum of spectral presheaves, ordinary bilinear presheaves in the cross-effect formula. The space of Poincaré objects classifies the hermitian exact functors whose sharp form transformation is an equivalence; the underlying stable category has all natural transformations.

## Construction

Compute the cross effect with the mapping spectrum out of $Q$ and the plain diagonal–bilinear adjunction. Stable Yoneda identifies that cross effect with the mapping spectrum to the conjugate dual functor. Perfectness follows from the two dualities. For a form on $f$, its sharp transformation is $fD_Q\to D_\Phi f^{\mathrm{op}}$, and the Poincaré condition is its invertibility.

## Depends on

- [Poincare infinity-categories](../poincare-infinity-category.md)
- [Duality-preserving hermitian functors](../duality-and-forms/duality-preserving-hermitian-functor.md)
- [Characterization by bilinear cross effect and exact remainder](../quadratic-structures/quadratic-functor-characterization.md)
- [The mapping spectrum of a stable ∞-category](../../stable-infinity-categories/mapping-spectrum.md)
- [The internal hermitian category of exact functors](../functor-categories/internal-hermitian-exact-functors.md)

## Proof depends on

- [The bilinear–quadratic diagonal adjunction](../quadratic-structures/bilinear-quadratic-diagonal-adjunction.md)
- [Perfect bilinear structures and coherent dualities](../duality-and-forms/perfect-bilinear-coherent-duality-equivalence.md)

## Expansion

1. Represent bilinear natural transformations by the composite of source and target dualities. Check its double-dual unit and identify nondegenerate forms with the duality-preserving exact functors, retaining the full stable category of transformations before taking form objects.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2 — [publication](https://doi.org/10.1007/s00029-022-00758-2). Checked edition: Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Definitions 6.2.1/6.2.3, Proposition 6.2.2, Remark 6.2.4 and Corollary 6.2.12, pp. 121–123 and 125.
