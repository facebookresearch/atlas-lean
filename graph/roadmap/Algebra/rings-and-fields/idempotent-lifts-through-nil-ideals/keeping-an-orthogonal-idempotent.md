# Lifting while keeping a prescribed idempotent orthogonal

Let $f:R\to S$ be a unital homomorphism of associative rings. Assume that every element of $\ker f$ is nilpotent. Suppose $b\in f(R)$ and $c\in R$ are idempotents, with $b f(c)=0$ and $f(c)b=0$ in $S$. Then some idempotent $e\in R$ satisfies

$$ f(e)=b,\qquad ec=0,\qquad ce=0. $$

The element $c$ is given in the source and is not replaced by another lift. Both orders of multiplication are part of the hypothesis and the conclusion.

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://arxiv.org/pdf/0901.0827v5), arXiv:0901.0827v5, §7.2, Corollary 7.5 and its proof, p. 107, for passing to the complementary corner after choosing an idempotent in the quotient-by-a-nilpotent-ideal setting. The pinned statement fixes the source idempotent and allows any nil kernel.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean#L235 "exists_isIdempotentElem_mul_eq_zero_of_ker_isNilpotent").
