# Gcd monoid structure

Let $M$ be a commutative monoid with zero. A gcd monoid structure requires cancellation of nonzero factors and specifies two operations $g,l:M\times M\to M$. For all $a,b\in M$:

- $g(a,b)$ divides both $a$ and $b$, and every common divisor divides $g(a,b)$.
- $g(a,b)l(a,b)$ and $ab$ are [associated](../association-by-a-unit/statement.md), meaning that one is the other times a unit.
- $l(0,a)=l(a,0)=0$.

Here $g$ chooses greatest common divisors and $l$ chooses least common multiples. No normalization of associates is prescribed.

## Sources

- Mathlib, [`GCDMonoid`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GCDMonoid/Basic.lean#L317-L333).
