# Proof by characteristic cases for a local ring

Let $R$ be a commutative local ring with identity, and fix an assertion $P$. Suppose that

1. whenever $\operatorname{char}(R)=p^e$ with $p$ prime and $e\geq1$, one has $P$;
2. a unital $\mathbb Q$-algebra structure on $R$ implies $P$; and
3. for every prime $p$, if $R$ has characteristic zero and admits a proper quotient of characteristic $p$, then $P$.

Then $P$ holds. The positive characteristic of the local ring in the first case can be a prime **power**, while the parameter in the third case is prime. No completeness or Noetherian assumption is required.

## Related results

- [Residue field of a local ring](../../../RingTheory/local-rings/local-rings-and-residue-fields/residue-field-local-ring.md)

## Sources

- The Stacks Project, *Commutative Algebra*, revision `58aa52616ac4dd2abbe09658e4f090f126371076`, [§10.160](https://stacks.math.columbia.edu/tag/0323), the three cases following Definition 10.160.4, comparing a complete local ring with its residue field. The pinned statement does not assume completeness.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [split_by_characteristic_localRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/CharP/MixedCharZero.lean#L360 "split_by_characteristic_localRing").
