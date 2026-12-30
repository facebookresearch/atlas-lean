# Principal real arcsine

Let $x\in\mathbb R$, and measure angles in radians. For $-1\le x\le1$, the real arcsine of $x$ is the unique angle in $[-\pi/2,\pi/2]$ whose sine is $x$. The total function takes the value $-\pi/2$ below $-1$ and $\pi/2$ above $1$.

## Idea

Restricting the angle makes the inverse single-valued. Extending by constants keeps it continuous when the input leaves the range of sine, but the extension is no longer an inverse there.

## Statements

- [Inverting sine on its increasing half-period](inverting-sine-on-its-increasing-half-period.md) (`Real.arcsin`)
- [Sine is strictly increasing on its principal half-period](sine-is-strictly-increasing-on-its-principal-half-period.md) (`Real.strictMonoOn_sin`)

## In Mathlib

- [Differentiating the extended arcsine away from the two endpoints](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/InverseDeriv.lean#L54 "Real.hasDerivAt_arcsin") (`Mathlib/Analysis/SpecialFunctions/Trigonometric/InverseDeriv`, `Real.hasDerivAt_arcsin`)
