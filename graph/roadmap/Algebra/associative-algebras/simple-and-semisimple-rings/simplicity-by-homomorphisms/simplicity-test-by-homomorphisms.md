# Testing simplicity by homomorphisms to nontrivial semirings

Let $R$ be a nontrivial ring with identity, not necessarily associative. The following are equivalent:

1. The only two-sided ideals of $R$ are the zero ideal and $R$ itself.
2. For every nontrivial semiring $S$ with identity, every unital homomorphism $R\to S$ is injective.

The targets in the test may have nonassociative multiplication. Nontrivial means $0\ne 1$, and a unital homomorphism preserves zero, one, addition and multiplication. In the formal statement the targets range over the same universe of types as $R$.

## Related results

- [Simplicity of a ring and its two-sided ideals](../simple-ring.md)

## Sources

- Rutgers, [*Mathematics 552, Algebra II*](https://sites.math.rutgers.edu/~tunnell/courses/552/552-sp21/AWnew.pdf), Spring 2021, §1.2, p. 1, for the two-sided ideal definition in ordinary rings. The test using possibly nonassociative semiring targets is the pinned result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsSimpleRing.iff_injective_ringHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleRing/Basic.lean#L81 "IsSimpleRing.iff_injective_ringHom").
