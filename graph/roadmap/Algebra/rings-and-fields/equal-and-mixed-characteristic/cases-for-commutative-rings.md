# Proof by characteristic cases for a commutative ring

Let $R$ be a commutative ring with identity. Fix an assertion $P$. To conclude $P$ it suffices to establish all three of the following implications:

1. For every $n>0$, if $\operatorname{char}(R)=n$, then $P$.
2. Given a unital $\mathbb Q$-algebra structure on $R$, one has $P$.
3. For every prime $p$, if $R$ has characteristic zero and has a proper quotient of characteristic $p$, then $P$.

The first case allows an arbitrary positive characteristic. This is a proof by exhaustive cases, not a claim that the data witnessing a case are unique.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [§10.160](https://stacks.math.columbia.edu/tag/0323), the three cases following Definition 10.160.4, comparing a complete local ring with its residue field. the case principle here applies to arbitrary commutative rings, rather than only the complete local rings in that discussion.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Proposition 10.9.3](https://stacks.math.columbia.edu/tag/00CP), the universal property for extending a homomorphism when the specified denominators map to units; here the denominators are the nonzero integers.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [split_by_characteristic](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/MixedCharZero.lean#L329 "split_by_characteristic").
