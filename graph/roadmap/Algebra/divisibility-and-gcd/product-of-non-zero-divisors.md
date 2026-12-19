# A finite product of non-zero-divisors

Let $M$ be a commutative monoid with zero, $T$ a finite index set and $u_j\in M$ for $j\in T$. Suppose every $u_j$ is a non-zero-divisor: for every $v\in M$, $u_jv=0$ implies $v=0$. Then $\prod_{j\in T}u_j$ is a non-zero-divisor. This includes the empty product $1$.

## Sources

- Mathlib, [`prod_mem_nonZeroDivisors_of_mem_nonZeroDivisors`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GroupWithZero/NonZeroDivisors.lean#L337-L339), `Mathlib.Algebra.GroupWithZero.NonZeroDivisors`, revision `fc4f59e577fe`.
