# Splitting a product at an interval endpoint

Let $m\le n\le k$ be natural numbers and let $f$ map the natural numbers into a commutative monoid. The product of $f(i)$ over $m\le i<n$, multiplied by the product over $n\le i<k$, equals the product over $m\le i<k$. An empty interval contributes the identity.

## Idea

The two half-open intervals meet without duplicating their common endpoint.

## Statements

- [Splitting a product at an interval endpoint](statement.md) — `Finset.prod_Ico_consecutive`.

## In Mathlib

- [Over the integers, passing between an inclusive interval and its half-open part — `Finset.prod_Icc_eq_prod_Ico_mul`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Interval.lean#L33 "Finset.prod_Icc_eq_prod_Ico_mul")
- [Restoring the omitted endpoint in a locally finite order — `Finset.prod_Ico_mul_eq_prod_Icc`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Order/BigOperators/Group/LocallyFinite.lean#L35 "Finset.prod_Ico_mul_eq_prod_Icc")
- [Removing the first index of a product over Fin(n+1) — `Fin.prod_univ_succ`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Fin.lean#L76 "Fin.prod_univ_succ")
