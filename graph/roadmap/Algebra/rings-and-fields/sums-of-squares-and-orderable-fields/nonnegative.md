# Sums of squares in an ordered semiring are nonnegative

Let $R$ be a unital semiring, not necessarily commutative, with a linear order. Assume $0<1$, translation preserves and reflects order, and multiplication on either side by a positive element preserves strict inequalities. Suppose also that whenever $a\le b$ there is $c\in R$ with $b=a+c$. Then $0\le s$ for every sum of squares $s$ in $R$.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, Proposition 1.1.6, p. 2, and Example 1.2.2 with Definition 1.2.1, p. 7, for squares and their sums in ordered fields; the arbitrary ordered semiring and additive-difference hypothesis are the pinned generality.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsSumSq.nonneg](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/SumsOfSquares.lean#L229 "IsSumSq.nonneg").
