# Lifting while keeping a prescribed idempotent orthogonal

Let $f:R\to S$ be a unital homomorphism of associative rings. Assume that every element of $\ker f$ is nilpotent. Suppose $b\in f(R)$ and $c\in R$ are idempotents, with $b f(c)=0$ and $f(c)b=0$ in $S$. Then some idempotent $e\in R$ satisfies

$$ f(e)=b,\qquad ec=0,\qquad ce=0. $$

The element $c$ is given in the source and is not replaced by another lift. Both orders of multiplication are part of the hypothesis and the conclusion.

## Sources

- J. Lambek, [*On the Ring of Quotients of a Noetherian Ring*](https://doi.org/10.4153/CMB-1965-019-6), *Canadian Mathematical Bulletin* 8 (1965), Part I, Lemma 1, p. 280, for a quotient by an ideal in the Jacobson radical modulo which idempotents lift. The lemma keeps a prescribed source idempotent fixed and imposes both orders of orthogonality. The pinned result uses a nil kernel and an idempotent in the image of the given map.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean#L235 "exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent").
