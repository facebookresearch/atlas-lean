# Common roots and vanishing leading coefficients at fixed sizes

Let $k$ be an algebraically closed field and $m,n$ positive integers. Write $f=\sum_{i=0}^{m}a_iX^i$ and $g=\sum_{j=0}^{n}b_jX^j$ in $k[X]$, allowing $a_m$ or $b_n$ to be zero. Then $\operatorname{Res}_{m,n}(f,g)$ vanishes exactly when at least one of the following holds:

- $f(\alpha)=g(\alpha)=0$ for some $\alpha\in k$;
- $a_m=b_n=0$.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../polynomial-ring.md)
- [Every field has an algebraic closure](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-existence.md)
- [Sylvester matrix of two polynomials](sylvester-matrix-of-two-polynomials.md)
- [Resultant as a Sylvester determinant](resultant-as-a-sylvester-determinant.md)

## Proof depends on

- [Sylvester matrix of two polynomials](sylvester-matrix-of-two-polynomials.md)
- [The determinant of a linear map is the determinant of its matrix in any basis](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-linear-maps/determinant-of-a-linear-map/det-to-matrix.md)

## Expansion

The proof needs the criterion that a square coefficient matrix over a field has zero determinant exactly when its homogeneous linear system has a nonzero solution (Milne, Proposition 7.27, p. 166).

## Sources

- J. S. Milne, [*Algebraic Geometry*](https://www.jmilne.org/math/CourseNotes/AG.pdf), v6.10 (11 November 2024), Chapter 7, §d, Proposition 7.27 and proof, p. 166, with the standing algebraically closed ground field; the discussion and Proposition 7.28, p. 167, identify the simultaneous leading-coefficient drop.
