# Derivatives of maps into products

Let $E,F,G$ be normed spaces over a nontrivially normed field. If $f:E→F$ and $g:E→G$ have Fréchet derivatives $A$ and $B$ at $x$, respectively, then $y↦(f(y),g(y))$ has derivative $v↦(A(v),B(v))$ at $x$.

## Idea

A single displacement in the domain drives both coordinates. Each coordinate has its own linear approximation, and those approximations form a pair.

## Statements

- [Pairing two derivatives](pairing-two-derivatives.md) (`HasFDerivAt.prodMk`)

## In Mathlib

- [Varying one scalar coordinate](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Pi.lean#L23 "hasDerivAt_update") (`Deriv/Pi`)
- [Pairing one-variable derivatives on a subset](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Prod.lean#L48 "HasDerivWithinAt.prodMk") (`Deriv/Prod`)
- [Varying one coordinate in a family of spaces](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Pi.lean#L25 "hasFDerivAt_update") (`FDeriv/Pi`)
- [Coordinatewise differentiability for a finite family with a product norm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/WithLp.lean#L38 "differentiableAt_piLp") (`FDeriv/WithLp`)
