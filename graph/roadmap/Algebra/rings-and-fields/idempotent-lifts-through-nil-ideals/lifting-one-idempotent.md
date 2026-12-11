# An idempotent in the image of a ring map with nil kernel lifts

Let $f:R\to S$ be a unital homomorphism of associative rings. Assume that every element of $\ker f$ is nilpotent. If $b\in f(R)$ satisfies $b^2=b$ in $S$, there is an $e\in R$ for which $e^2=e$ and $f(e)=b$. Only membership of this one element in the image is assumed; $f$ need not be surjective.

## Sources

- F. D. de Melo Hernández, C. A. Hernández Melo and H. Tapia-Recillas, [*On idempotents of a class of commutative rings*](https://arxiv.org/pdf/1904.12932v2), arXiv:1904.12932v2 (2 July 2019), Proposition 2.1, pp. 2–3, for lifting an idempotent from a quotient by a nil ideal. The pinned statement only requires the chosen target idempotent to lie in the image of the homomorphism.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [exists_isIdempotentElem_eq_of_ker_isNilpotent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean#L249 "exists_isIdempotentElem_eq_of_ker_isNilpotent").
