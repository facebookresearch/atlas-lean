# The homology Poincaré category of an isotropic subcategory

For an admissible isotropic $\mathcal L\subseteq(\mathcal C,Q)$ with right adjoint $p$ to the inclusion, define $\operatorname{Hlgy}(\mathcal L)=(\mathcal L^\perp/\mathcal L,q_!(Q|_{\mathcal L^\perp}))$, where $q$ is the raw Verdier projection and $q_!$ denotes left Kan extension along its opposite. This quotient is Poincaré and equivalent to the full subcategory $\mathcal L^\perp\cap D_Q(\mathcal L^\perp)$ with restricted form structure. Its duality is induced by $x\mapsto\operatorname{fib}(D_Qx\to D_Qp(x))$, using the dual of the counit and the inclusion of $p(x)$. The subcategory $\mathcal L$ is Lagrangian when this homology category is zero.

## Construction

The bilinear and linear parts vanish on the localized L-directions and hence descend to the quotient. The right adjoint to the projection is represented by the cofibre of the inclusion counit; it identifies the quotient with the harmonic intersection, which is duality-stable. Restriction of Q through this inverse gives the required structure equivalence and the displayed duality.

## Depends on

- [Admissible isotropic Poincaré subcategories](admissible-isotropic-poincare-subcategory.md)
- [Poincaré categories are closed under limits and colimits](../poincare-category-constructions/poincare-category-limits-colimits.md)
- [Exact Kan extension of quadratic and bilinear structures](../stable-completions/quadratic-left-kan-extension.md)
- [Classification of quadratic functors by Tate gluing](../quadratic-structures/quadratic-functor-tate-gluing-classification.md)

## Proof depends on

- [Restriction and Kan extension characterize Poincaré–Verdier sequences](../poincare-verdier-sequences/poincare-verdier-structure-criterion.md)

## Expansion

1. Descend the bilinear and linear parts across the raw quotient. Compute the right adjoint of localization by the cofiber of the counit and restrict to the harmonic subcategory, where the duality is the fibre of the dual counit.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Definition 3.2.5, Proposition 3.2.6 and Definition 3.2.7 with proof, pp. 74–75.
