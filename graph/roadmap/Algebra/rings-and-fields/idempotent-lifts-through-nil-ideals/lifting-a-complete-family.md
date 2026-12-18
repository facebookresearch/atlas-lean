# Lifting a finite orthogonal family whose sum is one

Let $f:R\to S$ be a unital homomorphism of associative rings. Assume that every element of $\ker f$ is nilpotent. Let $J$ be a finite index set and let $(b_j)_{j\in J}$ consist of idempotents in $f(R)\subseteq S$. Suppose $b_j b_k=0$ for $j\ne k$ and $\sum_{j\in J} b_j=1_S$. Then one can choose lifts $e_j\in R$ with all four properties

$$ e_j^2=e_j,\qquad f(e_j)=b_j,\qquad e_je_k=0\ (j\ne k),\qquad \sum_{j\in J}e_j=1_R. $$

In particular the sum requirement is imposed in $R$, not just after applying $f$.

## Sources

- J. Thévenaz, [*Lifting idempotents and Clifford theory*](https://infoscience.epfl.ch/server/api/core/bitstreams/bb2cf789-de90-45f8-83ac-9040919e8edd/content), *Commentarii Mathematici Helvetici* 58 (1983), §1, Theorem 1, pp. 86–87, for complete orthogonal lifts under the stated completeness and equivariance hypotheses. The proof on p. 87 explicitly uses ordinary orthogonal lifts summing to one in the nilpotent induction step before arranging equivariance. The pinned result requires only a nil kernel and imposes no group action.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean#L325 "CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker").
