# Line bundles rigidified along a section

Let $f\colon X\to S$ be a morphism of schemes with a section $e\colon S\to X$, so $f\circ e=\mathrm{id}_S$. For an $S$-scheme $T$, write $X_T=X\times_S T$ and let $e_T\colon T\to X_T$ be the induced section.

A **line bundle rigidified along $e_T$** is a pair $(\mathcal L,\alpha)$ consisting of an invertible $\mathcal O_{X_T}$-module $\mathcal L$ and a chosen isomorphism

$$
\alpha\colon\mathcal O_T\xrightarrow{\sim} e_T^*\mathcal L.
$$

An isomorphism from $(\mathcal L,\alpha)$ to $(\mathcal L',\alpha')$ over the same $T$ is an isomorphism $u\colon\mathcal L\to\mathcal L'$ with $e_T^*u\circ\alpha=\alpha'$. The choice of $\alpha$ is part of the data, not just the condition that $e_T^*\mathcal L$ be trivial.

## Depends on

- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Pullback](../../schemes-and-morphisms/sheaves-of-modules-on-schemes/line-bundles/line-bundle-pullback/pullback.md), for the pullback of an invertible sheaf
- `CategoryTheory.Limits.pullback` for the fibre product and `AlgebraicGeometry.Scheme.Modules.pullback` for the pullback functor on modules

## Sources

- [Stacks Project, Tag 0D24, as rendered on 2026-12-20 (copy accessed 15:41 UTC)](https://stacks.math.columbia.edu/tag/0D24), §99.11, the definition between Lemmas 99.11.4 and 99.11.5, for schemes and isomorphisms over a fixed $T$.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [pullbacks in a category](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L96) and [pullback of modules on schemes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/Modules/Sheaf.lean#L182), for the two constructions.
