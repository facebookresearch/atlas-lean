# Pulling back the subscheme of an ideal sheaf

Let $I$ be quasi-coherent ideal data on a scheme $Y$: an ideal on each affine open, compatible with localization to basic opens. Let $f:X→Y$ be a scheme map. Write $I_X$ for the ideal generated on $X$ by the pullbacks of these local ideals. The subscheme $Z(I_X)$ it defines is canonically isomorphic to $X×_Y Z(I)$, the pullback along $f$ of the closed immersion $Z(I)→Y$.

## Idea

Local equations on $Y$ become equations on $X$ by pulling back their coefficients. The fibre product describes that operation without choosing equations.

## Statements

- [Pulling back the subscheme of an ideal sheaf](statement.md) — `AlgebraicGeometry.Scheme.IdealSheafData.comapIso`.

## In Mathlib

- [Ideals on affine opens that agree under localization to basic opens](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/IdealSheaf/Basic.lean#L63 "AlgebraicGeometry.Scheme.IdealSheafData")
- [The subscheme defined by a quasi-coherent ideal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/IdealSheaf/Subscheme.lean#L452 "AlgebraicGeometry.Scheme.IdealSheafData.subscheme")
- [The ideal defining the subscheme on an irreducible component of a Noetherian scheme](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/IdealSheaf/IrreducibleComponent.lean#L48 "AlgebraicGeometry.Scheme.irreducibleComponentIdeal")
