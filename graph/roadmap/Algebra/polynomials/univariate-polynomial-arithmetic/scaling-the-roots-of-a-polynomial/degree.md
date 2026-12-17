# Root scaling preserves the degree

Let $p$ be a polynomial over a unital semiring $R$ and $s\in R$. With $S_s$ denoting root scaling, one has

$$\deg(S_s(p))=\deg(p).$$

Degree here takes the value $-\infty$ on the zero polynomial. The identity includes $s=0$ and does not require either $p$ or its leading coefficient to be a unit.

## Sources

- Jacob Campbell, Rafael Morales and Daniel Perales, [*Even Hypergeometric Polynomials and Finite Free Commutators*](https://arxiv.org/pdf/2502.00254v1), arXiv:2502.00254v1 (2025), §2.1, Notations 2.1–2.2, pp. 3–4, for dilation within the class of monic complex polynomials of degree $n$, with a nonzero scalar. The pinned equality also covers zero scale and the zero polynomial over a semiring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.degree_scaleRoots](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/ScaleRoots.lean#L72 "Polynomial.degree_scaleRoots").
