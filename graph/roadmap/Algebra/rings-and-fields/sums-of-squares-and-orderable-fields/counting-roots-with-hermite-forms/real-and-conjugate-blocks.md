# Real roots and conjugate pairs in the Hermite form

Let $R$ be a real closed field, $C=R(\mathrm i)$ with $\mathrm i^2=-1$, and $f,g\in R[X]$ with $f$ monic. Consider a diagonalization by congruence of $H(f,g)$ over $R$. A distinct root $x\in R$ of $f$ with $g(x)\ne0$ contributes one nonzero square term, positive if $g(x)>0$ and negative if $g(x)<0$. A conjugate pair $z,\overline z\in C\setminus R$ of roots with $g(z)\ne0$ contributes one positive and one negative square term. Roots where the weight vanishes contribute no nonzero term.

These are contributions in independent linear coordinates. A root repeated in $f$ is not counted once per occurrence: its multiplicity scales its term in the split expression.

## Depends on

- [The Hermite form as a sum over the roots of a split polynomial](split-expression.md)
- [Maximal proper preorderings of a field](../maximal-preorderings.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [The Hermite form as a sum over the roots of a split polynomial](split-expression.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

The proof uses splitting over $R(\mathrm i)$, conjugation, and independence of the evaluation forms at distinct roots by the Vandermonde argument of Remark 1.6.1(j)–(k). For a surviving conjugate pair the two squares recombine over $R$ with opposite signs.

## Expansion

Formalize the independent real linear forms obtained from the conjugate pairs in Schweighofer’s proof of Theorem 1.6.5, p. 27.

## Related results

- [Real closed field](https://github.com/facebookresearch/atlas-lean/blob/588b7a741f2e8052ee97f47ce46b6fd1197caeab/graph/roadmap/FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/real-closed-field.md)
- [Nonnegative elements are exactly the squares](https://github.com/facebookresearch/atlas-lean/blob/588b7a741f2e8052ee97f47ce46b6fd1197caeab/graph/roadmap/FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/nonnegative-squares.md)
- [Sylvester's law of inertia](../../../../LinearAlgebra/bilinear-and-quadratic-forms/sylvester-s-law-of-inertia/sylvester-law-of-inertia.md)

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, §1.6, proof of Theorem 1.6.5, printed p. 27, using Remarks 1.6.1(h),(k), pp. 24 and 26.
