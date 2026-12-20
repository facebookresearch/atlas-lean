# Commuting idempotents with nilpotent difference are equal

Let $R$ be an associative ring with identity, and let $e,d\in R$ satisfy $e^2=e$, $d^2=d$, and $ed=de$. If $e-d$ is nilpotent, then $e=d$. It is these two elements that must commute; the ambient ring need not be commutative.

## Sources

- F. D. de Melo Hernández, C. A. Hernández Melo and H. Tapia-Recillas, [*On idempotents of a class of commutative rings*](https://arxiv.org/pdf/1904.12932v2), arXiv:1904.12932v2 (2 July 2019), proof of Proposition 2.1, p. 3, for the vanishing of a nilpotent difference between idempotents in a commutative ring. The pinned version assumes commutativity of the two elements, not of the ambient ring. This commutative uniqueness argument occurs in the proof of the lifting result attributed to N. Jacobson, *Basic Algebra II* (Freeman, 1989), Proposition 7.14, p. 405 (not read; unverified), as identified by the authors in §2 of arXiv:1904.12932v2.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [eq_of_isNilpotent_sub_of_isIdempotentElem_of_commute](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Idempotents.lean#L334 "eq_of_isNilpotent_sub_of_isIdempotentElem_of_commute").
