# Common divisors of a finite family

Let $M$ be a commutative monoid with zero and normalized gcds, so each gcd is a chosen representative rather than just an associate class. Assume multiplication by every nonzero element of $M$ is injective. Let $S$ be a finite subset of an index set $J$, and let $f:J\to M$. Write $d$ for the gcd of the entries $f(i)$ with $i\in S$. For every $a\in M$,

$$a\mid d\quad\Longleftrightarrow\quad \forall i\in S,\ a\mid f(i).$$

The index set $S$ may be empty. Its gcd is then zero, which every element divides.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2, §1.3, p. 11, for the common-divisor characterization of the nonnegative gcd of a list of integers. The monoid statement, including the empty family, is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Finset.dvd_gcd_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GCDMonoid/Finset.lean#L136 "Finset.dvd_gcd_iff").
