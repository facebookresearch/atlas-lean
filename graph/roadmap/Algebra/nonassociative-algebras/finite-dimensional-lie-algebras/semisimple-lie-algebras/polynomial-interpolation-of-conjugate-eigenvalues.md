# Polynomial interpolation of conjugate eigenvalues

Let $V$ be a [finite-dimensional](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) complex vector space and $\alpha$ a complex-[linear](../../../modules/linear-map.md) endomorphism of $V$. Let $I$ be the set of distinct [eigenvalues](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) of $\alpha$, and let $n_a$ be the algebraic multiplicity of $a\in I$. Write

$$
V^a=\ker\bigl((\alpha-a\,\operatorname{id}_V)^{n_a}\bigr)
$$

for the primary space corresponding to $a$. There exists a [polynomial](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) $Q(T)\in\mathbb C[T]$ with $Q(0)=0$ such that

$$
Q(T)\equiv\overline a\pmod{(T-a)^{n_a}}
\qquad\text{for every }a\in I,
$$

where $\overline a$ is the complex conjugate of $a$. The endomorphism $Q(\alpha)$ acts on each $V^a$ as multiplication by $\overline a$.

## Depends on

- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Eigenvalues of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Linear map](../../../modules/linear-map.md)
- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

- [Chinese remainder theorem for pairwise comaximal ideals](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md)

## Sources

- J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (May 5, 2013), <https://www.jmilne.org/math/CourseNotes/LAG.pdf>: Chapter I, §1, proof of Proposition 1.22, p. 20, and Remark 1.23(b), p. 21.
- Version read: J. S. Milne, *Lie Algebras, Algebraic Groups, and Lie Groups*, version 2.00 (5 May 2013), PDF SHA-256 05c64b4c07d419fb67094d446167be4ec98f1e1bdccd9f066c7903d991d2815a.
