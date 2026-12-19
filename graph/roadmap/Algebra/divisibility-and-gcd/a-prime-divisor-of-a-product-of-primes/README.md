# A prime divisor of a product of primes

Let $M$ be a commutative monoid with zero in which nonzero factors cancel, and let $s$ be a finite multiset of prime elements of $M$. If a prime $p$ divides their product, some entry $q$ of $s$ is associated to $p$: there is a unit $u$ with $pu=q$. Here a unit is an invertible element.

## Idea

The ambiguity is by a unit, so literal equality with a factor is not generally justified.

## Statements

- [A prime divisor of a product of primes](statement.md) — `exists_associated_mem_of_dvd_prod`.

## In Mathlib

- [A prime dividing a list product of primes is a member of that list when the unit group is trivial — `mem_list_primes_of_dvd_prod`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/List/Prime.lean#L52 "mem_list_primes_of_dvd_prod")
