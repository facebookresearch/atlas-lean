# A principal open of a spectrum is the spectrum of a localization

Let $R$ be a commutative ring with identity and let $f\in R$. Let $D(f)$ be the open subscheme of $\operatorname{Spec}R$ whose points are the prime ideals of $R$ that do not contain $f$, and let $R[1/f]$ be the localization of $R$ at the powers of $f$.

There is an isomorphism of schemes $D(f)\cong\operatorname{Spec}R[1/f]$ over $\operatorname{Spec}R$: followed by the morphism $\operatorname{Spec}R[1/f]\to\operatorname{Spec}R$ that the localization map $R\to R[1/f]$ induces, it is the inclusion of $D(f)$ in $\operatorname{Spec}R$. In particular, $D(f)$ is an affine open. If $f$ is nilpotent, both schemes are empty.

## Sources

- Mathlib, [`AlgebraicGeometry.basicOpenIsoSpecAway`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Restrict.lean#L521-L527 "AlgebraicGeometry.basicOpenIsoSpecAway"), with [`AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Restrict.lean#L530-L533 "AlgebraicGeometry.basicOpenIsoSpecAway_hom_SpecMap") for its compatibility with the two morphisms to $\operatorname{Spec}R$.
