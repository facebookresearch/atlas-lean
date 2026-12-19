# Derivative of the reciprocal function

Let $K$ be a nontrivially normed field. For every $x \in K$ with $x \ne 0$, the function $K \to K$ given by $y \mapsto y^{-1}$ has derivative $-(x^2)^{-1}$ at $x$. The function takes the value $0$ at $0$ by convention; the derivative assertion excludes that point.

## Sources

- Mathlib, [`hasDerivAt_inv`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Inv.lean#L56 "hasDerivAt_inv") for the derivative and [`DivisionRing.inv_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Field/Defs.lean#L121 "DivisionRing.inv_zero") for the convention at zero.
