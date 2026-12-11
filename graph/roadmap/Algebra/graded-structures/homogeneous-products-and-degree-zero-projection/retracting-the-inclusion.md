# The degree-zero projection retracts the inclusion

Let $A=\bigoplus_{i\in I}A_i$ be an internally graded unital semiring. Assume $I$ is a commutative additive monoid with decidable equality and the canonical partial order, so $i\le j$ exactly when $j=i+k$ for some $k$. Write $p:A\to A_0$ for the degree-zero homomorphism and $u:A_0\hookrightarrow A$ for inclusion. For every $c\in A_0$,

$$p(u(c))=c.$$

The composite in this identity acts on $A_0$, not on the whole semiring.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [GradedRing.projZeroRingHom'_apply_coe](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/GradedAlgebra/Basic.lean#L294 "GradedRing.projZeroRingHom'_apply_coe").
