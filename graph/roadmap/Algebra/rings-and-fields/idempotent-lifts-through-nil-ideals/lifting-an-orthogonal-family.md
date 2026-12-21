# Simultaneous lifts of a finite orthogonal family

Let $f:R\to S$ be a unital homomorphism of associative rings. Assume that every element of $\ker f$ is nilpotent. Let $J$ be a finite set. Suppose $(b_j)_{j\in J}$ is a family of idempotents in $S$, each belonging to $f(R)$, and $b_j b_k=0$ for all distinct $j,k$. There are idempotents $(e_j)_{j\in J}$ in $R$ such that $f(e_j)=b_j$ for every $j$ and $e_je_k=0$ for all $j\ne k$. Neither family is required to sum to the identity.

## Sources

- J. Lambek, [*On the Ring of Quotients of a Noetherian Ring*](https://doi.org/10.4153/CMB-1965-019-6), *Canadian Mathematical Bulletin* 8 (1965), Part I, Proposition 1, p. 280, for an orthogonal set of nonzero idempotents in a quotient by an ideal contained in the Jacobson radical modulo which idempotents lift. The proposition allows countable sets; the pinned result treats finite indexed families, permits zero entries, and assumes the kernel is nil.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [OrthogonalIdempotents.lift_of_isNilpotent_ker](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean#L274 "OrthogonalIdempotents.lift_of_isNilpotent_ker").
