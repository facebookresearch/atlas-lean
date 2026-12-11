# A polynomial sequence indexed by exact degree

Let $R$ be a unital semiring; its multiplication need not be commutative. A **polynomial sequence indexed by degree** is a family $(P_n)_{n\in\mathbb N}$ in the central indeterminate $X$ satisfying $\deg(P_n)=n$ for every $n$. The degree here is the ordinary degree, with $\deg(0)=-\infty$. Thus $P_0$ must be a nonzero constant. No monicity, orthogonality or recurrence is part of the definition.

## Related results

- [Formally orthogonal polynomial family](../favard-s-theorem/is-formally-orthogonal.md)
- [Degree of the probabilists’ Hermite polynomial](https://github.com/facebookresearch/atlas-lean/blob/51076c7944ebed2c64a1246dc7581b2dbad09f6f/graph/roadmap/Algebra/orthogonal-polynomials/hermite-polynomials-and-gaussian-derivatives/degree.md)

## Sources

- T. H. Koornwinder, [*Orthogonal polynomials, a short introduction*](https://arxiv.org/pdf/1303.2825v2), arXiv:1303.2825v2 (11 November 2021), §2, pp. 1–2, especially (2.1), for the nonzero leading term of each member of a real orthogonal family. The abstract sequence here is defined over a semiring and does not require an inner product.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Sequence](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Sequence.lean#L42 "Polynomial.Sequence").
