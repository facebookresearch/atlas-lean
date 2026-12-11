# The probabilists’ Hermite polynomials

The probabilists’ Hermite polynomials $\mathrm{He}_n\in\mathbb Z[X]$ are defined starting with $\mathrm{He}_0=1$. For each $n\ge 0$, take the formal derivative of the current polynomial and set

$$\mathrm{He}_{n+1}=X\mathrm{He}_n-\mathrm{He}_n'.$$

Here multiplication by $X$ and differentiation both act on $\mathrm{He}_n$; the derivative is not taken after multiplying by $X$.

## Remarks

- [Polynomial termination for Hermite’s equation](https://github.com/facebookresearch/atlas-lean/blob/8b1ffd5c38eb8a8df1e7f9caa0f53b70354621a9/graph/roadmap/Analysis/special-functions/hermite-equation-at-zero/polynomial-termination.md)

## Sources

- Keith Y. Patarroyo, [*A digression on Hermite polynomials*](https://arxiv.org/pdf/1901.01648v1), arXiv:1901.01648v1 (7 January 2019), §1.1, p. 2, Definition 1 and Note 1 for the probabilists’ normalization; §2.1, p. 6, Lemma 3, (5)–(6), and §2.2, p. 8, (11), for the raising operator. The pinned definition constructs polynomials over the integers.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.hermite](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Hermite/Basic.lean#L47 "Polynomial.hermite").
