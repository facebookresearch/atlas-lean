# The elements obtained by projecting the identity

Let $R$ be a unital semiring, possibly noncommutative, and $I$ a set with decidable equality. Suppose that the left regular module of $R$ is an internal direct sum of left ideals $V_i$ indexed by $I$. This means that each $x\in R$ has a unique finitely supported family of coordinates $x_i\in V_i$ with $x=\sum_i x_i$.

Write $\pi_i(x)=x_i$, viewed in $R$. The element attached to the $i$th summand is defined by

$$e_i=\pi_i(1_R).$$

It is the coordinate of the identity for the specified decomposition, not an independent choice of a generator of $V_i$.

## Sources

- Ø. Solberg, [*Lecture Notes for MA3203 Ring Theory*](https://www.math.ntnu.no/emner/MA3203/2018v/lecture-notes-all.pdf), PDF of 20 April 2018, proof of Proposition 33(a), pp. 43–44, for extracting the summands of the identity in the finite decomposition used there for a left Artinian ring. The pinned definition starts with a given decomposition and does not require an Artinian ring or finite index set.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [DirectSum.idempotent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/DirectSum/Idempotents.lean#L33 "DirectSum.idempotent").
