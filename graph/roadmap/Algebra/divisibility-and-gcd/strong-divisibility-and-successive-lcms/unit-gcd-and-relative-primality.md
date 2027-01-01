# Unit gcd and relative primality

Let $M$ be a commutative monoid with zero equipped with a [gcd monoid structure](gcd-monoid.md). For $a,b\in M$, the element $\gcd(a,b)$ is a unit if and only if $a$ and $b$ are [relatively prime](../relative-primality-in-a-monoid/statement.md), meaning that every common divisor of $a$ and $b$ is a unit. Neither input is required to be nonzero.

## Sources

- Mathlib, [`gcd_isUnit_iff_isRelPrime`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GCDMonoid/Basic.lean#L385-L387).
