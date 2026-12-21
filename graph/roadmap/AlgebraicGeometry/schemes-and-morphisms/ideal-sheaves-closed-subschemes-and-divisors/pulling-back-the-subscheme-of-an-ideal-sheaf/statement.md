# Pulling back the subscheme of an ideal sheaf

Let $I$ be quasi-coherent ideal data on a scheme $Y$: an ideal on each affine open, compatible with localization to basic opens. Let $f:X→Y$ be a scheme map. Pull back the closed immersion $Z(I)→Y$ along $f$, and let $p:X×_Y Z(I)→X$ be the projection. The pulled-back ideal $I_X$ is the kernel ideal of $p$. There is a canonical isomorphism over $X$ from its closed subscheme $Z(I_X)$ to $X×_Y Z(I)$.

Source: Mathlib, [`AlgebraicGeometry.Scheme.IdealSheafData.comapIso`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/IdealSheaf/Functorial.lean#L42 "AlgebraicGeometry.Scheme.IdealSheafData.comapIso").
