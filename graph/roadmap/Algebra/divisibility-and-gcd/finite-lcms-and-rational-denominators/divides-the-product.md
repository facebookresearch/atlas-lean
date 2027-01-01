# The finite lcm divides the product

Let $M$ be a commutative monoid with zero and a normalized gcd structure. Assume multiplication by every nonzero element of $M$ is injective. For any finite subset $S\subseteq J$ and any family $f:J\to M$,

$$\operatorname{lcm}_{i\in S} f(i)\ \Bigm|\ \prod_{i\in S} f(i).$$

No coprimality or nonzero-entry hypothesis is needed. When $S$ is empty, both the lcm and the product are $1$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Finset.lcm_dvd_prod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GCDMonoid/FinsetLemmas.lean#L30 "Finset.lcm_dvd_prod").
