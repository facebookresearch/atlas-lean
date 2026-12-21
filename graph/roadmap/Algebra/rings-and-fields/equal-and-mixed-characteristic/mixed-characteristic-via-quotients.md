# Mixed characteristic witnessed by a proper quotient

Let $R$ be a commutative ring with identity. The characteristic of a ring is the nonnegative generator of the kernel of its canonical map from $\mathbb Z$. For a natural number $n$, the mixed-characteristic predicate $M_R(n)$ means that both of the following conditions hold:

- The map $\mathbb Z\to R$ is injective.
- There is an ideal $I\ne R$ for which the characteristic of $R/I$ is $n$.

The parameter in this predicate is any natural number, not necessarily prime or positive. In particular, at $n=0$ the second condition asks for a characteristic-zero quotient; it does not express a change to positive characteristic. The witness is a proper ideal, not necessarily a maximal one.

## Related results

- [Quotient ring of a commutative ring by an ideal](../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md)

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [§10.160](https://stacks.math.columbia.edu/tag/0323), the three cases following Definition 10.160.4, comparing a complete local ring with its residue field. The predicate here is more general: it uses any commutative ring and any proper quotient of the stated characteristic.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MixedCharZero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/MixedCharZero.lean#L82 "MixedCharZero").
