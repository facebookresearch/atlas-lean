# Finite sums of squares

On a set $R$ with addition, multiplication and a distinguished zero, the sums of squares form the smallest subset containing $0$ and closed under every operation $s\mapsto (a\cdot a)+s$ for $a\in R$. Thus the starting expression is $0$; each step places one new square on its left. No associativity of either operation is required for this definition.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, Notation 1.1.18, p. 6, for the usual finite sum in a ring, including the empty sum; the inductive definition needs fewer operations and no ring laws.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsSumSq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/SumsOfSquares.lean#L42 "IsSumSq").
