# The pairing right adjoint to forgetting Poincare structure

For hermitian(C,Q) and Poincaré(E,Ψ), postcomposition with Pair(C,Q)→(C,Q) gives Map_Catp((E,Ψ),Pair(C,Q))≃Map_Cath((E,Ψ),(C,Q)). Thus Pair is right adjoint to the inclusion Cat_p→Cat_h, with its full coherent functoriality.

## Proof sketch

In the internal Poincaré category of exact functors from $(\mathcal E,\Psi)$
to $\operatorname{Pair}(\mathcal C,Q)$, use the full subcategory obtained from
$\operatorname{Fun}_{\mathrm{ex}}(\mathcal E,\mathcal C^{\mathrm{op}})$ by
postcomposition with $i$. It has right adjoint given by postcomposition with
$p$, since $i\dashv p$. The pairing form vanishes on $i\mathcal C^{\mathrm{op}}$,
and $\ker p=j\mathcal C$ is its dual image. Thus orthogonality to the internal
subcategory says pointwise that a functor takes values in
$(i\mathcal C^{\mathrm{op}})^\perp=i\mathcal C^{\mathrm{op}}$; the internal
subcategory is a Lagrangian. Recognition identifies the internal category
with the pairing category of the hermitian exact functors to $(\mathcal C,Q)$.
The algebraic Thom comparison then gives the mapping-space equivalence, and
the final-object property in the comma category gives the right adjoint.

## Depends on

- [Pairing Poincare objects classify hermitian forms](pairing-poincare-hermitian-form-equivalence.md)
- [Recognition by a Lagrangian pairing construction](lagrangian-pairing-recognition.md)
- [The internal hermitian category of exact functors](../functor-categories/internal-hermitian-exact-functors.md)
- [The Poincaré category of exact functors](../grothendieck-witt-delooping/poincare-exact-functor-category.md)

## Proof depends on

- [Lagrangian subcategories and metabolic Poincaré ∞-categories](lagrangian-subcategory.md)
- [The canonical Lagrangian of a pairing category](pairing-canonical-lagrangian.md)
- [Pairing projections, kernels and adjoints](pairing-projections-kernels-adjoints.md)

## Expansion

1. Construct the actual source-native coherent categories and functors and prove the stated comparison; preserve all generic infinity-category, spectrum-model and raw quotient assumptions.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories I: Foundations, Selecta Mathematica 29, article 10 (2023), DOI 10.1007/s00029-022-00758-2. — [publication](https://doi.org/10.1007/s00029-022-00758-2). Author version arXiv:2009.07223v3, 27 December 2021; numbered locators and printed pages refer to that edition. Proposition 7.3.15 and its proof, pp. 160–162, especially the pointwise Lagrangian and adjunction on p. 161.
