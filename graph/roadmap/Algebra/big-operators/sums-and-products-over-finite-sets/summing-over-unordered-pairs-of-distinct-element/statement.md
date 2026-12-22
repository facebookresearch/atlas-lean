# Summing over unordered pairs of distinct elements

Let $A$ be a linearly ordered type, $S$ a finite subset of $A$, and $M$ an additive commutative monoid. Let $p$ be an $M$-valued function on all unordered pairs of elements of $A$, including pairs with repeated entries. Sum $p$ over the unordered pairs drawn from $S$ after excluding those with equal entries. This equals the sum over ordered pairs $(i,j)$ in $S$ with $i<j$, evaluating $p$ on the unordered pair represented by $(i,j)$.

Source: Mathlib, [`Finset.sum_sym2_filter_not_isDiag`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Sym.lean#L25 "Finset.sum_sym2_filter_not_isDiag").
