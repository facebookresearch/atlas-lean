# Rational scalars are detected by the characteristics of proper quotients

Let $R$ be a commutative ring with identity. There exists a $\mathbb Q$-algebra structure on $R$ if and only if $R/I$ has characteristic zero for every ideal $I\ne R$. Here a $\mathbb Q$-algebra structure is specified by a unital homomorphism $\mathbb Q\to R$; the statement does not assume in advance that $\mathbb Q$ embeds in $R$. In particular, the criterion permits the zero ring, which has no proper ideals.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Proposition 10.9.3](https://stacks.math.columbia.edu/tag/00CP), the universal property for extending a homomorphism when the specified denominators map to units; here the denominators are the nonzero integers.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [§10.160](https://stacks.math.columbia.edu/tag/0323), the three cases following Definition 10.160.4, comparing a complete local ring with its residue field. the rational-scalar case there is local, while the pinned equivalence tests all proper quotients of an arbitrary commutative ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [EqualCharZero.nonempty_algebraRat_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/MixedCharZero.lean#L277 "EqualCharZero.nonempty_algebraRat_iff").
