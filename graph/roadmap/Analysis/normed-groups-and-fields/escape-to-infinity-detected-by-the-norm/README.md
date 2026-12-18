# Escape to infinity detected by the norm

Let $E,F$ be normed additive commutative groups with $E$ proper. Suppose $f:E→F$ satisfies: for every real $M$ there is a real $r$ such that $‖x‖>r$ implies $‖f(x)‖>M$. Then $f$ tends from the cocompact filter on $E$ to that on $F$. Proper means that closed metric balls in $E$ are compact. The filter conclusion means that outside a sufficiently large compact subset of $E$, the values avoid any prescribed compact subset of $F$.

## Idea

Compact target sets have bounded norm. Once the source point goes far enough, its image misses each such compact set.

## Statements

- [A norm-growth condition preserves the cocompact filter](a-norm-growth-condition-preserves-the-cocompact.md) (`Filter.tendsto_cocompact_cocompact_of_norm`)

## In Mathlib

- [Vanishing at infinity from a small-norm estimate outside a ball](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/ZeroAtInfty.lean#L46 "zero_at_infty_of_norm_le") (`Analysis/Normed/Group/ZeroAtInfty`)
- [Describing the cobounded filter by large norm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Group/Bounded.lean#L34 "comap_norm_atTop'") (`Analysis/Normed/Group/Bounded`)
