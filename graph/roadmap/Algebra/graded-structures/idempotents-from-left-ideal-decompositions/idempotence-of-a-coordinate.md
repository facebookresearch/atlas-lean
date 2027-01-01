# Each coordinate of the identity is idempotent

Let $R$ be a unital semiring with a decomposition of its left regular module as an internal direct sum of left ideals $V_i$. The index set $I$ has decidable equality and can be infinite. If $e_i$ is the coordinate in $V_i$ of $1_R$, viewed as an element of $R$, then

$$e_i^2=e_i\qquad(i\in I).$$

This is idempotence for multiplication in $R$. It does not assert that the coordinate is nonzero, primitive or central.

## Sources

- Ø. Solberg, [*Lecture Notes for MA3203 Ring Theory*](https://www.math.ntnu.no/emner/MA3203/2018v/lecture-notes-all.pdf), PDF of 20 April 2018, proof of Proposition 33(a), pp. 43–44, for the calculation of $e_i^2$ in the finite left-Artinian decomposition in that proof. Primitivity of the coordinates in that construction is not part of the general statement here.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [DirectSum.isIdempotentElem_idempotent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/DirectSum/Idempotents.lean#L40 "DirectSum.isIdempotentElem_idempotent").
