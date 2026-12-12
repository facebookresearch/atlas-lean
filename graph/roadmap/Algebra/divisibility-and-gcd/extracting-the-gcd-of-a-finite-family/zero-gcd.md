# When the gcd of a finite family is zero

Let $M$ be a commutative monoid with zero and normalized gcds. Assume multiplication by every nonzero element of $M$ is injective. For a finite subset $S$ of an index set $J$ and a family $f:J\to M$, one has

$$\gcd_{i\in S} f(i)=0\quad\Longleftrightarrow\quad f(i)=0\text{ for every }i\in S.$$

This includes $S=\varnothing$: the condition on its entries is vacuous and the empty gcd is zero. Entries with indices outside $S$ play no role.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Finset.gcd_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GCDMonoid/Finset.lean#L188 "Finset.gcd_eq_zero_iff").
