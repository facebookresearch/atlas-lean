# An idempotent in the image of a ring map with nil kernel lifts

Let $f:R\to S$ be a unital homomorphism of associative rings. Assume that every element of $\ker f$ is nilpotent. If $b\in f(R)$ satisfies $b^2=b$ in $S$, there is an $e\in R$ for which $e^2=e$ and $f(e)=b$. Only membership of this one element in the image is assumed; $f$ need not be surjective.

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://arxiv.org/pdf/0901.0827v5), arXiv:0901.0827v5, §7.2, Proposition 7.3, pp. 106–107, for a quotient by a nilpotent ideal. The pinned existence result assumes only elementwise nilpotence of the kernel and an idempotent in the image.
- The Stacks Project, [the noncommutative idempotent correction lemma](https://github.com/stacks/stacks-project/blob/58aa52616ac4dd2abbe09658e4f090f126371076/algebra.tex#L6385-L6399), revision `58aa52616ac4dd2abbe09658e4f090f126371076`, for correcting an element of a possibly noncommutative algebra with nilpotent defect.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [exists_isIdempotentElem_eq_of_ker_isNilpotent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean#L249 "exists_isIdempotentElem_eq_of_ker_isNilpotent").
