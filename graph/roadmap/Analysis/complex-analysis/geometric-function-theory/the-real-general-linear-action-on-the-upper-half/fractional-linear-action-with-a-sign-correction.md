# Fractional linear action with a sign correction

Let $g$ be an invertible real two-by-two matrix with rows $(a,b)$ and $(c,d)$, and let $z\in\mathbb C$ lie in the upper half-plane, meaning $\operatorname{Im}z>0$. Put $w=(az+b)/(cz+d)$. The complex coordinate of $g\cdot z$ is $w$ if $\det g>0$ and $\overline w$ if $\det g<0$. Here $g\cdot z$ denotes the given matrix action, $\det g=ad-bc$, and the bar denotes complex conjugation. The two sign cases exhaust invertible matrices.

Source: Mathlib, [`UpperHalfPlane.coe_smul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/UpperHalfPlane/MoebiusAction.lean#L188 "UpperHalfPlane.coe_smul").
