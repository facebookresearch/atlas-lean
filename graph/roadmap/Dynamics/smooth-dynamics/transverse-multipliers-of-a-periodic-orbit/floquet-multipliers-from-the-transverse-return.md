# Floquet multipliers from the transverse return

Let $M$ be the fixed-time derivative over one period of a nonconstant periodic orbit and $A$ its transverse return derivative. Their characteristic polynomials satisfy

$$\det(zI_n-M)=(z-1)\det(zI_{n-1}-A).$$

Thus the full list of Floquet multipliers is the list of transverse multipliers with **one occurrence** of $1$ added, counting algebraic multiplicities. This does not exclude further occurrences of $1$ in the transverse list. The transverse list is independent both of the point chosen on the orbit and of the local transverse section through that point.

## Depends on

- [Fixed-time and section-return linearizations](fixed-time-and-section-return-linearizations.md)
- [Characteristic polynomial of an operator](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Proof depends on

- [Flow-direction block in the period derivative](flow-direction-block-in-the-period-derivative.md)
- [The characteristic polynomial of an endomorphism with an invariant submodule](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/charpoly-eq-charpoly-restrict-mul-charpo.md): use the invariant velocity line and the induced action on its quotient, represented by the transverse block.
- [Eigenvalues are the roots of the characteristic polynomial](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/has-eigenvalue-iff-is-root-charpoly.md)
- [Isomorphic modules give the same characteristic polynomials](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/charpoly-eq-of-linear-equiv.md)

## Expansion

Attach the change-of-base-time conjugacy (3.127), §3.6, p. 93, used on p. 316 to make the one-period spectrum independent of the chosen point of the orbit.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=328), AMS Graduate Studies in Mathematics 140, author’s preliminary version, §12.2, Theorem 12.4 and its final block calculation, pp. 317–318; §12.1, p. 316, phase independence, using §3.6, p. 93, (3.127).
