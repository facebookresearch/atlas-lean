# Increasing pairs enumerate the nondiagonal unordered pairs in a sum

Let $I$ be linearly ordered, $S\subseteq I$ finite, and $M$ a commutative additive monoid. Let $p$ take an unordered pair from $I$ (repetitions allowed) to an element of $M$. The sum of $p$ over the unordered pairs from $S$ with unequal entries equals the sum of $p(\{i,j\})$ over ordered pairs $i,j\in S$ with $i<j$. If $S$ has fewer than two elements both sums are zero.

## Idea

Sorting the two entries chooses a representative of each unordered pair without dividing a sum by two. This works even in an additive monoid where division by two is not available.

Source: Mathlib, [`Finset.sum_sym2_filter_not_isDiag`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Sym.lean#L25 "Finset.sum_sym2_filter_not_isDiag").

## Statements

- [Increasing pairs enumerate the nondiagonal unordered pairs in a sum](statement.md)
