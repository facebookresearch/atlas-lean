# Real roots and conjugate pairs in the Hermite form

Let $R$ be a real closed field, ordered so that its nonnegative elements are exactly its squares, let $C=R(\mathrm i)$ with $\mathrm i^2=-1$, and take $f,g\in R[X]$ with $f$ monic of degree $d$. For $y\in C$ write $L_y=\sum_{j=0}^{d-1}y^jT_j$. Let $x$ run over the distinct roots of $f$ in $R$ with $g(x)\ne0$, with multiplicities $a_x$, and let $\{z,\overline z\}$ run over the pairs of conjugate roots of $f$ in $C\setminus R$ with $g(z)\ne0$. Then there are linear forms $u_z,v_z$ with coefficients in $R$, one pair for each such conjugate pair, such that $u_z+\mathrm i v_z$ is a multiple of $L_z$ by an element of $C$, the forms $L_x$, $u_z$, $v_z$ together are linearly independent over $R$, and

$$H(f,g)=\sum_x a_x\,g(x)\,L_x^2+2\sum_{\{z,\overline z\}}\bigl(u_z^2-v_z^2\bigr).$$

Since each $a_x$ is a positive integer and $R$ has characteristic zero, the coefficient $a_x\,g(x)$ has the sign of $g(x)$.

## Depends on

- [The Hermite form as a sum over the roots of a split polynomial](split-expression.md)
- [Real closed field](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/real-closed-field.md)
- [In an ordered real closed field the nonnegative elements are the squares](../../../../FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/squares-and-powers-in-real-closed-fields/nonnegative-squares.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [The Hermite form as a sum over the roots of a split polynomial](split-expression.md)
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

The proof uses splitting over $R(\mathrm i)$, conjugation, and independence of the evaluation forms at distinct roots by the Vandermonde argument of Reminder 1.6.1(j)–(k). For a surviving conjugate pair the two squares recombine over $R$ with opposite signs.

## Expansion

Formalize the independent real linear forms obtained from the conjugate pairs in Schweighofer’s proof of Theorem 1.6.5, p. 27.

## Related results

- [Sylvester's law of inertia](../../../../LinearAlgebra/bilinear-and-quadratic-forms/sylvester-s-law-of-inertia/sylvester-law-of-inertia.md)

## Sources

- Markus Schweighofer, [*Real Algebraic Geometry, Positivity and Convexity*](https://arxiv.org/pdf/2205.04211v1), lecture notes, arXiv:2205.04211v1, §1.6, proof of Theorem 1.6.5, printed p. 27, using Reminder 1.6.1(h),(k), pp. 24 and 26.
