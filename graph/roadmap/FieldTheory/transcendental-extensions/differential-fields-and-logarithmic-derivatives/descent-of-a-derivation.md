# Descent of a derivation through a surjective algebra map

Let $R$ be a commutative semiring with identity, and let $A$ and $B$ be commutative rings with identity equipped with $R$-algebra structures. Let $\pi:A\to B$ be a surjective $R$-algebra homomorphism. Suppose that $d:A\to A$ is an $R$-linear derivation and that $d(\ker\pi)\subseteq\ker\pi$.

The induced $R$-linear derivation $\bar d:B\to B$ satisfies

$$
\bar d(\pi(a))=\pi(d(a))\qquad(a\in A).
$$

Thus the right-hand side gives the same value for every representative of a given element of $B$.

## Sources

- Pinned Mathlib: [Derivation.liftOfSurjective_apply](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/Basic.lean#L432 "Derivation.liftOfSurjective_apply") for the [induced derivation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Derivation/Basic.lean#L428 "Derivation.liftOfSurjective").
