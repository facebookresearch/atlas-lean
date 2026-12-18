# Legendre polynomial eigenmodes

The finite-energy order-zero Legendre problem has a complete orthogonal family of eigenfunctions $P_n$, $n=0,1,2,\ldots$, in $L^2((-1,1),dx)$. The eigenvalue belonging to $P_n$ is $n(n+1)$. Thus $-((1-x^2)P_n')'=n(n+1)P_n$ on the open interval; completeness means that the finite linear combinations of the $P_n$ are dense in the square-integral norm. The finite-energy condition excludes solutions unbounded at either singular endpoint; no additional endpoint conditions are imposed.

## Depends on

- [Associated Legendre functions on the interval](associated-legendre-functions-on-the-interval.md)
- [Finite-energy Legendre problem](finite-energy-legendre-problem.md)
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Proof depends on

- [Hilbert basis of orthogonal polynomials on $[-1, 1]$](../../../../hilbert-spaces/orthonormal-bases/orthogonal-polynomial-hilbert-basis.md): the linked statement provides a polynomial Hilbert basis by degree; identifying it, up to normalization, with the unshifted Rodrigues polynomials is the step used here.

## Expansion

Attach the polynomial differential identity (Ivrii, §8.1.1, (8.1.10)–(8.1.11), p. 271) and the finite-energy eigenbasis and endpoint exclusion stated in Hunter and Nachtergaele, Example 10.32, p. 272.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf#page=29), World Scientific, §10.5, Example 10.32, p. 272, (10.39) and the spectral and endpoint assertions immediately following it.
- Victor Ivrii, [*Partial Differential Equations*, §8.1.1, (8.1.10)–(8.1.11), p. 271](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=281), Toronto PDF build of 28 January 2026, read 16 December 2026 (preface dated 7 June 2021), for the differential equation and unshifted Rodrigues formula. Hunter and Nachtergaele’s Example 10.32 gives the finite-energy eigenfamily, completeness and endpoint assertion.
