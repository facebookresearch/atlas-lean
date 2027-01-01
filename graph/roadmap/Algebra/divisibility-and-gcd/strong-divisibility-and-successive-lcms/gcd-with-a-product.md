# A gcd with a product divides the product of the gcds

Let $M$ be a commutative monoid with zero equipped with a [gcd monoid structure](gcd-monoid.md). For all $k,x,y\in M$,

$$
\gcd(k,xy)\mid \gcd(k,x)\gcd(k,y).
$$

The factors may be zero. There is no relative primality hypothesis.

## Sources

- Mathlib, [`gcd_mul_dvd_mul_gcd`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GCDMonoid/Basic.lean#L595).
