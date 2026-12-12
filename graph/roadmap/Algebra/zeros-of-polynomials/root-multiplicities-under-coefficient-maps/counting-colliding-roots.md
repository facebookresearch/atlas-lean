# The total count of roots with a common image bounds its multiplicity

Let $A$ be a commutative integral domain, $B$ a commutative ring with decidable equality, and $f:A\to B$ a unital homomorphism. Let $p\in A[X]$ have nonzero coefficientwise image $p_f$. Form a multiset by taking the roots of $p$ **in $A$**, each with its multiplicity, and applying $f$ to every entry. For each $b\in B$, the number of occurrences of $b$ in this mapped multiset is at most the multiplicity of $b$ in $p_f$.

Coincident images contribute separately to the count. The target need not be a domain: the right side is defined by divisibility by powers of $X-b$, not by counting a target root multiset.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.count_map_roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L947 "Polynomial.count_map_roots").
