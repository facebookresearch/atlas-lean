# Summing over unordered pairs of distinct elements

Let $A$ be a linearly ordered type, $S$ a finite subset of $A$, and $M$ an additive commutative monoid. Let $p$ be an $M$-valued function on all unordered pairs of elements of $A$, including pairs with repeated entries. Sum $p$ over the unordered pairs drawn from $S$ after excluding those with equal entries. This equals the sum over ordered pairs $(i,j)$ in $S$ with $i<j$, evaluating $p$ on the unordered pair represented by $(i,j)$.

## Idea

Using the smaller member first chooses one representative per unordered pair without dividing by two.

## Statements

- [Summing over unordered pairs of distinct elements](statement.md) — `Finset.sum_sym2_filter_not_isDiag`.
