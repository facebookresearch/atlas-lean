# Termwise injectivity of a resolution functor

Let $k$ be a field and let $\mathcal C$ be the category of Nisnevich sheaves of abelian groups on a small smooth site $\mathrm{Sm}/k$. Fix a functor $I:\mathrm{Ch}(\mathcal C)\to\mathrm{Ch}(\mathcal C)$ and a natural quasi-isomorphism $\eta_C:C\to I(C)$, with $I(C)$ K-injective for every unbounded cochain complex $C$.

The resolution functor is termwise injective if

$$
\text{for every }C\in\mathrm{Ch}(\mathcal C)\text{ and every }n\in\mathbb Z,
\qquad I(C)^n\text{ is an injective object of }\mathcal C.
$$

For an injective sheaf $J$, every morphism $F\to J$ extends along every monomorphism $F\hookrightarrow G$ of sheaves of abelian groups. This condition on the terms is a refinement of the specified K-injective resolution data.

## Sources

- The definition at revision 27b12d40e7e5a3d6a5b777d1a8a0c95d1e919bb9: [termwise injectivity](https://github.com/facebookresearch/atlas-lean/blob/27b12d40e7e5a3d6a5b777d1a8a0c95d1e919bb9/MathlibExt/AlgebraicGeometry/MotivicRealizationComparisons.lean#L95), lines 93–97; the resolution functor and augmentation are defined in [the resolution data](https://github.com/facebookresearch/atlas-lean/blob/27b12d40e7e5a3d6a5b777d1a8a0c95d1e919bb9/MathlibExt/AlgebraicGeometry/PointedMotivicModels.lean#L150), lines 142–155.
