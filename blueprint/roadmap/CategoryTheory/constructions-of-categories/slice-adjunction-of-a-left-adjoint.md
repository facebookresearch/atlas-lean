# Slice adjunction induced by a left adjoint

Let $F:\mathcal C\to\mathcal D$ be left adjoint to $G:\mathcal D\to\mathcal C$,
with unit $\eta:1_{\mathcal C}\to GF$, and suppose $\mathcal C$ has pullbacks.
For $B\in\mathcal C$, the functor

$$
F_B:\mathcal C/B\longrightarrow\mathcal D/FB,\qquad
(U\xrightarrow{a}B)\longmapsto(FU\xrightarrow{Fa}FB)
$$

has a right adjoint. It applies $G$ to a structure arrow $x:X\to FB$ and pulls
$Gx:GX\to GFB$ back along $\eta_B:B\to GFB$, giving

$$
GX\times_{GFB}B\longrightarrow B
$$

with the second projection. In Mathlib the right adjoint is
`Over.post G ⋙ Over.pullback (a.unit.app B)`, where `a` is the given adjunction.
No pullbacks in $\mathcal D$, preservation of pullbacks by $F$, full faithfulness or
topos hypothesis is required for this individual slice adjunction.

## Sources

- Mathlib, [`CategoryTheory.Over.postAdjunctionLeft`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/Over/Pullback.lean#L125 "CategoryTheory.Over.postAdjunctionLeft"),
  `Mathlib.CategoryTheory.Comma.Over.Pullback`.
