# Testing common multiples of a finite family

Let $M$ be a commutative monoid with zero equipped with normalized gcds and lcms, so the lcm has a specified representative. Assume multiplication by every nonzero element of $M$ is injective. For a finite subset $S$ of an index set $J$ and a function $f:J\to M$, write $L$ for the lcm of the entries $f(i)$ with $i\in S$.

For any $a\in M$,

$$L\mid a\quad\Longleftrightarrow\quad \forall i\in S,\ f(i)\mid a.$$

The empty family is allowed: its lcm is $1$, and the condition on its entries is vacuous.

## Sources

- Victor Shoup, [*A Computational Introduction to Number Theory and Algebra*](https://shoup.net/ntb/ntb-v2.pdf), version 2, §1.3, printed p. 11, for the common-multiple characterization for a list of integers. The general monoid statement and empty-family convention are from Mathlib.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Finset.lcm_dvd_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GCDMonoid/Finset.lean#L61 "Finset.lcm_dvd_iff").
