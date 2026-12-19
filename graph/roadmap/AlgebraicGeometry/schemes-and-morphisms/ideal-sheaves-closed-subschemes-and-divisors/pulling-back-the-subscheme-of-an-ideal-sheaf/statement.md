# Pulling back the subscheme of an ideal sheaf

Let $I$ be quasi-coherent ideal data on a scheme $Y$: an ideal on each affine open, compatible with localization to basic opens. Let $f:X→Y$ be a scheme map. Write $I_X$ for the ideal generated on $X$ by the pullbacks of these local ideals. The subscheme $Z(I_X)$ it defines is canonically isomorphic to $X×_Y Z(I)$, the pullback along $f$ of the closed immersion $Z(I)→Y$.

Source: Mathlib, [`AlgebraicGeometry.Scheme.IdealSheafData.comapIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/IdealSheaf/Functorial.lean#L42 "AlgebraicGeometry.Scheme.IdealSheafData.comapIso").
