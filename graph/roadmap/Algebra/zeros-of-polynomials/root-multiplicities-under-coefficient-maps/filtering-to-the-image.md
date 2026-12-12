# Filtering roots to the image recovers the original root multiset

Let $f:A\hookrightarrow B$ be an injective unital homomorphism of commutative integral domains. Assume membership in $f(A)$ is decidable. For any $p\in A[X]$, take the root multiset of its coefficientwise image $p_f$ in $B$ and retain just the entries lying in $f(A)$, with their multiplicities. The result equals the multiset obtained by sending every root of $p$ in $A$, counted with multiplicity, through $f$.

Only the target roots in the image are retained. No splitting assumption is made, and the zero polynomial has empty root multiset on both sides.

## Related results

- [Descending a split factorization through an injective coefficient map](https://github.com/facebookresearch/atlas-lean/blob/51e605a71694a8fcfac6d3c2d671fd3b9f623680/graph/roadmap/Algebra/zeros-of-polynomials/polynomials-splitting-into-linear-factors/descent.md)

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.filter_roots_map_range_eq_map_roots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Roots.lean#L996 "Polynomial.filter_roots_map_range_eq_map_roots").
