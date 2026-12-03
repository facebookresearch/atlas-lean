# Carathéodory's convexity theorem

Let $E$ be a module over a linearly ordered field $\mathbb k$ and let $s \subseteq E$. Every point of the convex hull of $s$ lies in the convex hull of a finite affinely independent subset of $s$. Consequently, in $\mathbb R^n$ every point of the convex hull of $s$ is a convex combination of at most $n + 1$ points of $s$, because an affinely independent family in $\mathbb R^n$ has at most $n + 1$ members.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: `convexHull_eq_union`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Convex/Caratheodory.lean#L104-L106.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: `AffineIndependent.card_le_finrank_succ`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/AffineSpace/FiniteDimensional.lean#L346-L347, for the bound on affinely independent families.
