# Pulling back the subscheme of an ideal sheaf

Let $I$ be quasi-coherent ideal data on a scheme $Y$: an ideal on each affine open, compatible with localization to basic opens. Let $f:X→Y$ be a scheme map. Pull back the closed immersion $Z(I)→Y$ along $f$, and let $p:X×_Y Z(I)→X$ be the projection. The pulled-back ideal $I_X$ is the kernel ideal of $p$. There is a canonical isomorphism over $X$ from its closed subscheme $Z(I_X)$ to $X×_Y Z(I)$.

## Idea

The construction starts with a closed subscheme over $X$ and takes its kernel ideal. Forming the subscheme of that ideal recovers the same object over $X$, not just an abstractly isomorphic scheme.

## Statements

- [Pulling back the subscheme of an ideal sheaf](statement.md) — `AlgebraicGeometry.Scheme.IdealSheafData.comapIso`.

## In Mathlib

- [Ideals on affine opens that agree under localization to basic opens](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/IdealSheaf/Basic.lean#L63 "AlgebraicGeometry.Scheme.IdealSheafData")
- [The subscheme defined by a quasi-coherent ideal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/IdealSheaf/Subscheme.lean#L452 "AlgebraicGeometry.Scheme.IdealSheafData.subscheme")
- [The ideal defining the subscheme on an irreducible component of a Noetherian scheme](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/IdealSheaf/IrreducibleComponent.lean#L48 "AlgebraicGeometry.Scheme.irreducibleComponentIdeal")
