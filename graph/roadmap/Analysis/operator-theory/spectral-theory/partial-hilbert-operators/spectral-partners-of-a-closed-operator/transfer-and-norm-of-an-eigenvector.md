# Transfer and norm of an eigenvector

Let $A$ be a closed densely defined operator on a separable complex Hilbert space and put $H_0=A^*A$, $H_1=AA^*$ on their natural domains. Let $u\in D(H_0)$ satisfy $H_0u=Eu$ with $u\ne0$. Then $Au\in D(H_1)$ and

$$H_1(Au)=E(Au),\qquad \|Au\|=\sqrt E\,\|u\|.$$

For $E>0$ this gives a nonzero eigenvector of the other product; for $E=0$ the image is zero.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Real square root](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [The two adjoint products and their zero modes](the-two-adjoint-products-and-their-zero-modes.md): nonnegativity gives $E\ge0$, and the zero-energy space is precisely the kernel of $A$.
- [Unitary equivalence off the two nullspaces](unitary-equivalence-off-the-two-nullspaces.md)
- [Polar decomposition of a closed densely defined operator](../../spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): on a vector of energy $E$, the nonnegative square root acts by $\sqrt E$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=226), 2nd ed., AMS Graduate Studies in Mathematics 157, §8.4, eigenvector and norm clauses of Theorem 8.6, p. 214, and their explanation on p. 215; the kernel identities just before the theorem, p. 214.
