# Iterating right multiplication

Let $M$ be a monoid and $a\in M$. For each natural number $r$, the $r$-fold iterate of $x\mapsto xa$ on $M$ is the map

$$
x\longmapsto xa^r.
$$

The zeroth iterate is the identity map and $a^0=1$. The monoid need not be commutative.

## Sources

- Mathlib, [`mul_right_iterate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Basic.lean#L188-L190 "mul_right_iterate"). For the notation: [`Nat.iterate`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Logic/Function/Iterate.lean#L40-L42 "Nat.iterate").
