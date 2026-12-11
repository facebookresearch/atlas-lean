# Every ring ordering is a proper preordering

Suppose a subsemiring $P$ of a commutative ring $R$ with identity is an ordering: $P\cup(-P)=R$ and $P\cap(-P)$ is a prime ideal. Then every square in $R$ belongs to $P$, and $-1$ does not. Thus $P$ is a proper preordering. This implication does not say that every proper preordering is an ordering.

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), arXiv:2205.04211v1 (May 2022), Proposition 3.1.8, p. 60.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Subsemiring.IsOrdering.isPreordering](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Ordering/Defs.lean#L104 "Subsemiring.IsOrdering.isPreordering").
