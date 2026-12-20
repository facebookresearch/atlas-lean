# The real general linear action on the upper half-plane

Let $g$ be an invertible real two-by-two matrix with rows $(a,b)$ and $(c,d)$, and let $z\in\mathbb C$ lie in the upper half-plane, meaning $\operatorname{Im}z>0$. Put $w=(az+b)/(cz+d)$. The complex coordinate of $g\cdot z$ is $w$ if $\det g>0$ and $\overline w$ if $\det g<0$. Here $g\cdot z$ denotes the given matrix action, $\det g=ad-bc$, and the bar denotes complex conjugation. The two sign cases exhaust invertible matrices.

## Idea

The ordinary fractional transformation changes the sign of the imaginary part when the determinant is negative. Conjugation then sends the image back to the upper half-plane.

## Statements

- [Fractional linear action with a sign correction](fractional-linear-action-with-a-sign-correction.md) (`UpperHalfPlane.coe_smul`)

## In Mathlib

- [Locating the unique fixed point of a positive-determinant elliptic matrix](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/UpperHalfPlane/FixedPoints.lean#L152 "UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt") (`Mathlib/Analysis/Complex/UpperHalfPlane/FixedPoints`, `UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt`)
- [Properness of the determinant-one orbit map at the imaginary unit](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/UpperHalfPlane/ProperAction.lean#L101 "UpperHalfPlane.isProperMap_smul_I") (`Mathlib/Analysis/Complex/UpperHalfPlane/ProperAction`, `UpperHalfPlane.isProperMap_smul_I`)
