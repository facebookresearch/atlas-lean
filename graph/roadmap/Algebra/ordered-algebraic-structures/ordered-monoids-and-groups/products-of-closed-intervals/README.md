# Products of closed intervals

On a preordered type with multiplication monotone separately in each argument, every product $xy$ with $a\le x\le b$ and $c\le y\le d$ lies in $[ac,bd]$.

## Idea

The conclusion is only containment. For example, in $\mathbb{N}$ the pointwise product of $[2,3]$ with itself contains $4,6,9$ but misses $5$.

## Statements

- [Products of closed intervals](statement.md) — `Set.Icc_mul_Icc_subset'`.

## In Mathlib

- [The same product bound for finite closed intervals](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Pointwise/Finset/Interval.lean#L42 "Finset.Icc_mul_Icc_subset'")
