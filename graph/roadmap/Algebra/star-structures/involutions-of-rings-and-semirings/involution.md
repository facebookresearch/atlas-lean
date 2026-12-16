# An involution as an isomorphism to the opposite semiring

Let $R$ be a unital semiring, not necessarily commutative. Its opposite semiring $R^{\mathrm{op}}$ has the same addition, zero and one, but the product of $x$ and $y$ in $R^{\mathrm{op}}$ is $yx$ in $R$.

An **involution** of $R$ is a semiring isomorphism $R\to R^{\mathrm{op}}$ whose underlying function $x\mapsto x^*$ satisfies $(x^*)^*=x$ for every $x\in R$. Thus the function is additive, preserves zero and one, and satisfies $(xy)^*=y^*x^*$, with the product on the right taken in $R$. Applying the function twice uses the identification of the underlying sets of $R$ and $R^{\mathrm{op}}$. For a commutative semiring the identity reverses products as required. Thus an involution need not have order exactly two.

## Sources

- John Voight, [*Quaternion Algebras*](https://jvoight.github.io/quat-book.pdf), version 1.0.7u (5 August 2026), Definition 3.2.1 and §3.2.2, p. 36, for the opposite-algebra description of a field-linear involution on an algebra over a field. The pinned definition takes a unital semiring and specifies no field or scalar-linearity hypothesis.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [RingInvo](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/RingInvo.lean#L35 "RingInvo").
