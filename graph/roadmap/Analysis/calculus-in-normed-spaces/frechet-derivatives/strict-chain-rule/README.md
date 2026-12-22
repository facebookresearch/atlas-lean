# Strict chain rule

Let $E,F$ be normed spaces over a nontrivially normed field $K$, and let $G$ be a topological $K$-module with continuous addition and scalar multiplication. If $f:E→F$ has strict derivative $A$ at $x$ and $g:F→G$ has strict derivative $B$ at $f(x)$, then $g∘f$ has strict derivative $B∘A$ at $x$.

## Idea

Strict derivatives approximate differences between two nearby inputs. The first approximation sends their separation through $A$; the second sends the result through $B$.

## Statements

- [Strict chain rule](strict-chain-rule.md) (`HasStrictFDerivAt.comp`)

## In Mathlib

- [The one-variable chain rule along a filter](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Comp.lean#L74 "HasDerivAtFilter.scomp") (`Deriv/Comp`)
- [Precomposing with scalar multiplication](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/CompMul.lean#L45 "deriv_comp_mul_left") (`Deriv/CompMul`)
- [Translating the input before differentiating](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Shift.lean#L31 "HasDerivAt.comp_const_add") (`Deriv/Shift`)
