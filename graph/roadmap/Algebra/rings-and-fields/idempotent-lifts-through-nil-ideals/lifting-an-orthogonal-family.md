# Simultaneous lifts of a finite orthogonal family

Let $f:R\to S$ be a unital homomorphism of associative rings. Assume that every element of $\ker f$ is nilpotent. Let $J$ be a finite set. Suppose $(b_j)_{j\in J}$ is a family of idempotents in $S$, each belonging to $f(R)$, and $b_j b_k=0$ for all distinct $j,k$. There are idempotents $(e_j)_{j\in J}$ in $R$ such that $f(e_j)=b_j$ for every $j$ and $e_je_k=0$ for all $j\ne k$. Neither family is required to sum to the identity.

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://arxiv.org/pdf/0901.0827v5), arXiv:0901.0827v5, §7.2, Corollary 7.5, p. 107, for complete systems over a quotient by a nilpotent ideal. The pinned assertion does not require completeness or a common nilpotence exponent.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [OrthogonalIdempotents.lift_of_isNilpotent_ker](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean#L274 "OrthogonalIdempotents.lift_of_isNilpotent_ker").
