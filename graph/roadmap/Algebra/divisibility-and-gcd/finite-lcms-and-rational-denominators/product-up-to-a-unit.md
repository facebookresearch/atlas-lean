# The lcm of pairwise relatively prime entries agrees with their product up to a unit

Let $M$ be a commutative monoid with zero and a normalized gcd structure. Assume multiplication by every nonzero element of $M$ is injective. Let $S$ be a finite subset of an index set $J$, and let $f:J\to M$. Suppose that whenever $i,j\in S$ are distinct, every common divisor of $f(i)$ and $f(j)$ is a unit of $M$.

Let $L$ be the lcm of the entries on $S$ and $P$ their product. Then $L$ and $P$ are associated: there exists a unit $u$ of $M$ such that $Lu=P$. The conclusion is up to a unit, not literal equality with the chosen lcm.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Finset.associated_lcm_prod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/GCDMonoid/FinsetLemmas.lean#L33 "Finset.associated_lcm_prod").
