# Bell numbers for multisets

For a multiset $m$ of natural numbers, let $S$ be the set of distinct entries and $c_k$ the multiplicity of $k$. Its Bell number is the multinomial coefficient for the counts $(kc_k)_{k\in S}$ multiplied by $\prod_{k\in S,\ k>0}\prod_{j=0}^{c_k-1}\binom{jk+k-1}{k-1}$. The multinomial coefficient divides $(\sum_{k\in S}kc_k)!$ by $\prod_{k\in S}(kc_k)!$; empty products are one. Adding or removing zero entries leaves the value unchanged: they add nothing to the numerator’s factorial argument, their denominator factor is $0!=1$, and the binomial product omits size zero. Thus the empty multiset and every multiset consisting only of zeros have Bell number $1$.

## Idea

With positive block sizes, the multinomial first sorts the labels into pools by block size. Inside a pool, equal-sized blocks must not acquire an artificial ordering.

## Statements

- [The Bell number for prescribed block sizes](the-bell-number-for-prescribed-block-sizes.md) (`Multiset.bell`)

## In Mathlib

- [`Nat.bell`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/Enumerative/Bell.lean#L201 "Nat.bell") — The ordinary Bell numbers forget the prescribed block sizes.
