# Iterating a power map on a monoid

Let $M$ be a monoid, not necessarily commutative, and let $k,r$ be natural numbers. The $r$-fold iterate of $x\mapsto x^k$ on $M$ is the map

$$
x\longmapsto x^{k^r}.
$$

The zeroth iterate is the identity. Zeroth powers are one, including $0^0=1$ in the natural-number exponent.

## Sources

- Mathlib, [`pow_iterate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L215-L217 "pow_iterate"). For the notation: [`Nat.iterate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/Iterate.lean#L40-L42 "Nat.iterate").
