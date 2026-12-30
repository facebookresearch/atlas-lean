# Eigenspaces of the matrix exponential

Let $A \in \mathbb C^{n \times n}$ ($n \ge 1$) and let $\exp(A) = \sum_{k=0}^{\infty} A^k / k!$ be the [matrix exponential](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md).

For every $\alpha \in \mathbb C$, every vector $u$ in the [eigenspace](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md) $\ker(A - \alpha I)$ satisfies $\exp(A) u = e^\alpha u$, and $\ker(\exp(A) - e^\alpha I) = \bigoplus_{k \in \mathbb Z} \ker(A - (\alpha + 2\pi i k) I)$.

## Depends on

- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Jordan block](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/jordan-block.md)
- [Exponential of a complex square matrix](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)
- [Eigenspace of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Characteristic polynomial of an operator](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)

## Proof depends on

- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md)
- [Field theory reading route](../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), §2, item 4: the characteristic polynomial splits over $\mathbb C$.
- [Jordan normal form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md)
- [Intertwining passes to the exponential](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/exp-mul-eq-mul-exp-of-mul-eq.md): apply this to the inclusion of each Jordan block in the original space.
- [Exponential of a time-scaled Jordan block](../one-parameter-groups-of-matrices/exponential-of-a-jordan-block.md): take $t=1$.
- [Equality of complex exponential values](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/equality-of-complex-exponential-values.md)

## Expansion

Check the eigenspace formula against Lemma 3.3. On a Jordan block with eigenvalue $\mu$, the exponential has diagonal and first superdiagonal $e^\mu$. If $e^\mu\ne e^\alpha$, solve the shifted triangular system from the bottom to see that its kernel is zero. Otherwise the kernel is the first coordinate line. Group those lines by the distinct values of $\mu$ in $\alpha+2\pi i\mathbb Z$; only finitely many contribute.

## Related topics

- [Jordan block sizes and eigenvalue multiplicities of the unit-time map](../one-parameter-groups-of-matrices/jordan-block-sizes-and-multiplicities-of-the-unit-time-map.md): the block sizes and the algebraic and geometric multiplicities, including coincident exponential values.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, AMS, 2012, Section 3.1, Lemma 3.3 and its proof, p. 64, and Problem 3.6, p. 66 (definition of the Stirling numbers of the first kind).
- Gerald Teschl, [*Errata to Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/errata.pdf), updated October 2, 2026, entries for pages 62 and 64; read in the copy with SHA-256 8f59481862eed68fb393d1a5a30e6be725ce441488134d439ac6571b0ba18b17, alongside the author's preliminary version of the book with SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e.
