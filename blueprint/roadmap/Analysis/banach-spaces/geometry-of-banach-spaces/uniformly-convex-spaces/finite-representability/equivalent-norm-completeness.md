# Equivalent norms preserve topology and completeness

An equivalent norm N with constants a,b on a K-normed space E induces the same topology; identity in either direction is bounded linear, with norms at most b and $a^{-1}$. E is complete for one norm if and only if it is complete for the other.

## Proof sketch

The two norm inequalities make identity bi-Lipschitz. Cauchy sequences and convergence transfer in both directions, giving completeness. The operator estimates use the same fixed constants.

## Depends on

- [Equivalent norms on the same vector space](equivalent-banach-norm.md)

## Sources

- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/MetricSpace/Cauchy.lean), Cauchy/completeness under a uniform equivalence.
- R. C. James, Super-Reflexive Banach Spaces, Canadian Journal of Mathematics24 (1972),896–904 — [source edition](https://doi.org/10.4153/CJM-1972-089-7), Theorem2, isomorphic invariance convention.
