# Positive quotient characteristic obstructs rational scalars

Let $R$ be a commutative ring with identity of characteristic zero. There is no unital homomorphism $\mathbb Q\to R$ if and only if there exist an integer $n>0$ and a proper ideal $I\subsetneq R$ for which $R/I$ has characteristic $n$. The existential condition concerns a quotient; it does not say that the ring $R$ has positive characteristic or that this particular $n$ is prime.

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [Proposition 10.9.3](https://stacks.math.columbia.edu/tag/00CP), the universal property for extending a homomorphism when the specified denominators map to units; here the denominators are the nonzero integers.
- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [§10.160](https://stacks.math.columbia.edu/tag/0323), the three cases following Definition 10.160.4, comparing a complete local ring with its residue field. the local situation motivates the distinction, whereas the pinned obstruction is for every characteristic-zero commutative ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [isEmpty_algebraRat_iff_mixedCharZero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/MixedCharZero.lean#L292 "isEmpty_algebraRat_iff_mixedCharZero").
