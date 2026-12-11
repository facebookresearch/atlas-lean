# The support ideal of a sign-spanning subsemiring

Let $S$ be a subsemiring of a unital ring $R$, whose multiplication need not be commutative. Suppose $S$ is **sign-spanning**: for every $r\in R$ one has $r\in S$ or $-r\in S$. The **support ideal** of $S$ is the left ideal with underlying set

$$\{r\in R:r\in S\ \text{and}\ -r\in S\}.$$

In particular it is an additive subgroup closed under left multiplication by elements of $R$. The construction does not assume that $S$ is a proper preordering, that $2$ is invertible, or that this ideal is prime.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), arXiv:2205.04211v1 (May 2022), proof of Proposition 3.1.9, p. 61, for the ideal-closure calculation using sign coverage in a commutative ring. The pinned construction uses left ideals and does not require commutativity.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Subsemiring.supportIdeal](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/Subsemiring/Support.lean#L44 "Subsemiring.supportIdeal").
