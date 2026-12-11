# Recognizing a ring ordering by a negative-product test

Let $P$ be a proper preordering in a commutative ring $R$ with identity. Then $P$ is an ordering if and only if it satisfies the following test for every $a,b\in R$:

$$-(ab)\in P\quad\Longrightarrow\quad a\in P\ \text{or}\ b\in P.$$

This is a test on the preordering $P$ itself. Its premise is not that $ab$ belongs to the support, and sign coverage need not be assumed in addition to the test.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), arXiv:2205.04211v1 (May 2022), Proposition 3.2.1, p. 64. In its product test, replacing the second variable by its negative gives the displayed form.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Subsemiring.IsPreordering.isOrdering_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Ordering/Basic.lean#L46 "Subsemiring.IsPreordering.isOrdering_iff").
