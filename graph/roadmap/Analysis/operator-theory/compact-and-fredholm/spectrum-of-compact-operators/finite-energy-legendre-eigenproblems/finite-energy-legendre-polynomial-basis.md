# Legendre polynomial eigenmodes

The finite-energy order-zero Legendre problem has a complete orthogonal family of eigenfunctions $P_n$, $n=0,1,2,\ldots$, in $L^2((-1,1),dx)$. The eigenvalue belonging to $P_n$ is $n(n+1)$. Thus $-((1-x^2)P_n')'=n(n+1)P_n$ on the open interval; completeness means that the finite linear combinations of the $P_n$ are dense in the square-integral norm. The finite-energy condition excludes solutions unbounded at either singular endpoint; no additional endpoint conditions are imposed.

## Depends on

- [Associated Legendre functions on the interval](associated-legendre-functions-on-the-interval.md)
- [Finite-energy Legendre problem](finite-energy-legendre-problem.md)
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Differential equation of the Legendre polynomials](differential-equation-of-the-legendre-polynomials.md): the eigenvalue identity in the order-zero convention.
- [Boundedness at the Legendre endpoints](boundedness-at-the-legendre-endpoints.md): the exclusion of singular unbounded solutions under the energy hypothesis.

## Proof depends on

- [Differential equation of the Legendre polynomials](differential-equation-of-the-legendre-polynomials.md): use the eigenvalue equation for each mode and for both polynomials in the orthogonality argument.
- [Boundedness at the Legendre endpoints](boundedness-at-the-legendre-endpoints.md): apply the finite-energy endpoint bound to exclude unbounded solutions.
- [Spanning all polynomials up to and including a given degree](../../../../../Algebra/orthogonal-polynomials/polynomial-sequences-as-bases/span-through-a-cutoff.md): the Rodrigues polynomial of degree $n$ has leading coefficient $(2n)!/(2^n(n!)^2)$, a unit over $\mathbb R$. Through each cutoff $m$, the modes $P_0,\ldots,P_m$ therefore span all real polynomials of degree at most $m$.
- [Hilbert basis of orthogonal polynomials on $[-1, 1]$](../../../../hilbert-spaces/orthogonal-polynomial-hilbert-basis.md): density of the real polynomials by degree. The comparison with the Rodrigues family uses the nonzero leading coefficient in each degree.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): integration of the polynomial boundary term for orthogonality at distinct eigenvalues.
- Continuity of polynomials and their derivatives on a compact interval, invariance of Lebesgue integrals under removal of the endpoints, and approximation of a complex function by its real and imaginary parts separately.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, §10.5, Example 10.32, p. 272](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=29), World Scientific (2001), (10.39) and the paragraph following it, for the complete orthogonal family, the eigenvalues and the endpoint statements (not read; unverified).
- Victor Ivrii, [*Partial Differential Equations*, §8.1.1, (8.1.10)–(8.1.11), p. 271](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=281), University of Toronto, snapshot of 7 June 2021, PDF built 28 January 2026, for the differential equation and Rodrigues normalization.
