# A proper preordering from containment of sums of squares

Let $R$ be a commutative ring with identity and $S\subseteq R$ a subsemiring, so $0,1\in S$ and $S$ is closed under addition and multiplication. Suppose $S$ contains every finite sum of squares in $R$ and $-1\notin S$. Then $S$ is a proper preordering of $R$: it contains every square and excludes $-1$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Subsemiring.IsPreordering.of_sumSq_le](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Ordering/Defs.lean#L89-L90), with [Subsemiring.IsPreordering](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/Ring/Ordering/Defs.lean#L62-L65) and [Subsemiring.mem_sumSq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Ring/SumsOfSquares.lean#L206-L208).
