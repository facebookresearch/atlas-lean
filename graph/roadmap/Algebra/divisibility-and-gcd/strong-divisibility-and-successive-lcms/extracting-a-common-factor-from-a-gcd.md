# Extracting a common factor from a gcd

Let $M$ be a commutative monoid with zero equipped with a [gcd monoid structure](gcd-monoid.md). For any $a,b,c\in M$, the elements

$$
\gcd(ab,ac)\quad\text{and}\quad a\gcd(b,c)
$$

are [associated](../association-by-a-unit/statement.md): they differ by multiplication by a unit. This includes $a=0$. The chosen gcd representatives need not make the two expressions equal.

## Sources

- Mathlib, [`gcd_mul_left'`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GCDMonoid/Basic.lean#L513-L514).
