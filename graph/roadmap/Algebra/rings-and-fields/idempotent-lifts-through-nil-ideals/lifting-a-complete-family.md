# Lifting a finite orthogonal family whose sum is one

Let $f:R\to S$ be a unital homomorphism of associative rings. Assume that every element of $\ker f$ is nilpotent. Let $J$ be a finite index set and let $(b_j)_{j\in J}$ consist of idempotents in $f(R)\subseteq S$. Suppose $b_j b_k=0$ for $j\ne k$ and $\sum_{j\in J} b_j=1_S$. Then one can choose lifts $e_j\in R$ with all four properties

$$ e_j^2=e_j,\qquad f(e_j)=b_j,\qquad e_je_k=0\ (j\ne k),\qquad \sum_{j\in J}e_j=1_R. $$

In particular the sum requirement is imposed in $R$, not just after applying $f$.

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://arxiv.org/pdf/0901.0827v5), arXiv:0901.0827v5, §7.2, Definition 7.4 and Corollary 7.5, p. 107, for the finite complete system when the map is a quotient by a nilpotent ideal. The pinned theorem assumes instead that each kernel element is nilpotent and each target idempotent has a preimage.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean#L325 "CompleteOrthogonalIdempotents.lift_of_isNilpotent_ker").
