# A finite left-ideal decomposition gives complete orthogonal idempotents

Let $R$ be a unital semiring, not necessarily commutative. Suppose $R$ is the internal direct sum of a finite family $(V_i)_{i\in I}$ of left ideals of $R$, viewed as left $R$-modules, with decidable equality on $I$. Write $e_i$ for the $V_i$-coordinate of $1_R$. These elements form a complete family of orthogonal idempotents:

$$e_i^2=e_i,\qquad e_i e_j=0\quad(i\ne j),\qquad \sum_{i\in I} e_i=1_R.$$

The orthogonality equation holds for every ordered pair of distinct indices. It is the **index set** that is finite; the ideals themselves need not be finite sets. If the index set is empty, the last equality reads $0_R=1_R$.

## Sources

- Ø. Solberg, [*Lecture Notes for MA3203 Ring Theory*](https://www.math.ntnu.no/emner/MA3203/2018v/lecture-notes-all.pdf), PDF of 20 April 2018, proof of Proposition 33(a), pp. 43–44, for decomposing the identity into orthogonal idempotents in a left Artinian ring. The pinned result only assumes a finite decomposition into left ideals of a semiring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [DirectSum.completeOrthogonalIdempotents_idempotent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/DirectSum/Idempotents.lean#L46 "DirectSum.completeOrthogonalIdempotents_idempotent").
