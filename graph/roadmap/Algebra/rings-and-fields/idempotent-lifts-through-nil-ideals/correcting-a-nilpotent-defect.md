# A polynomial correction for a nilpotent idempotency defect

Let $R$ be an associative ring with identity, $x\in R$, and $n\in\mathbb N$. If $(x-x^2)^n=0$, then the element

$$1-(1-x^n)^n$$

is idempotent in $R$. No commutativity of $R$ or invertibility of an integer in $R$ is required.

## Sources

- F. D. de Melo Hernández, C. A. Hernández Melo and H. Tapia-Recillas, [*On idempotents of a class of commutative rings*](https://arxiv.org/pdf/1904.12932v2), arXiv:1904.12932v2 (2 July 2019), proof of Proposition 2.1, pp. 2–3, for constructing an idempotent by a polynomial in a representative whose defect is nilpotent. That proof uses a binomial sum, not the displayed polynomial; the exact closed formula is the pinned Mathlib result. The preprint attributes the underlying quotient-lifting result, not the displayed closed formula, to N. Jacobson, *Basic Algebra II* (Freeman, 1989), Proposition 7.14, p. 405 (not read; unverified), as identified by the authors in §2 of arXiv:1904.12932v2.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [isIdempotentElem_one_sub_one_sub_pow_pow](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean#L191 "isIdempotentElem_one_sub_one_sub_pow_pow").
