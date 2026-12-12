# The identity involution on a commutative ring

Let $R$ be a commutative ring with identity. The **identity involution** is the isomorphism $R\to R^{\mathrm{op}}$ that sends each $x\in R$ to the same element in the opposite ring. Its underlying function is the identity. Here reversing a product does not change it: $xy=yx$. This specifies one involution, not a uniqueness assertion.

## Sources

- John Voight, [*Quaternion Algebras*](https://jvoight.github.io/quat-book.pdf), version 1.0.7u (5 August 2026), Example 3.2.7, p. 37, for the identity on a field as an algebra over itself. The commutative-ring construction is the pinned definition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RingInvo.id](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RingInvo.lean#L114 "RingInvo.id").
