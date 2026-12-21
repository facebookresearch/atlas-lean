# Eigenvalues and Jordan structure of the matrix exponential

Let $A \in \mathbb C^{n \times n}$ ($n \ge 1$) and let $\exp(A) = \sum_{k=0}^{\infty} A^k / k!$ be the [matrix exponential](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md). Then:

1. for every $\alpha \in \mathbb C$, every vector $u$ in the [eigenspace](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md) $\ker(A - \alpha I)$ satisfies $\exp(A) u = e^\alpha u$, and $\ker(\exp(A) - e^\alpha I) = \bigoplus_{k \in \mathbb Z} \ker(A - (\alpha + 2\pi i k) I)$;
2. every [Jordan block](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/jordan-block.md) of $A$ of size $m$ for [eigenvalue](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) $\alpha$ is mapped to a Jordan block of $\exp(A)$ of the same size $m$ for eigenvalue $e^\alpha$; in particular, the algebraic multiplicity (root multiplicity of the [characteristic polynomial](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)) and geometric multiplicity ($\dim \ker(\exp(A) - e^\alpha I)$) of $e^\alpha$ for $\exp(A)$ equal the sums of the respective multiplicities of all eigenvalues of $A$ differing from $\alpha$ by integer multiples of $2\pi i$.

## Depends on

- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Jordan block](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/jordan-block.md)
- [Exponential of a complex square matrix](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)
- [Eigenspace of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Characteristic polynomial of an operator](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)

## Proof depends on

- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md)

## Expansion

- Prove that for a single nilpotent Jordan block $N \in \mathbb C^{m \times m}$ with superdiagonal entries $1$, the upper-triangular matrix $U$ with entries $U_{j, k} = \frac{(j - 1)!}{(k - 1)!} s(k - 1, j - 1)$, built from the signed Stirling numbers of the first kind $s(k, j)$ (the coefficients in $x(x - 1) \cdots (x - k + 1) = \sum_{j=0}^k s(k, j) x^j$), is invertible, with $(U^{-1})_{j, k} = \frac{(j - 1)!}{(k - 1)!} S(k - 1, j - 1)$ for the numbers $S(l, k)$ determined by $\sum_{k} S(l, k) s(k, j) = \delta_{j, l}$ (stated without proof in Teschl, 2012, Section 3.1, proof of Lemma 3.3, p. 64, with the inverse relation as corrected in the errata).
- Prove that the signed Stirling numbers of the first kind satisfy $\sum_{l = j + 1}^{k} \binom{l}{j} s(k, l) = k\, s(k - 1, j)$ for $0 \le j \le k - 1$ (stated without proof in Teschl, 2012, Section 3.1, proof of Lemma 3.3, p. 64).
- Prove that $U^{-1} (\exp(N) - I) U = N$: the columns $u_1, \dots, u_m$ of $U$ satisfy $\exp(N) u_k = u_k + u_{k - 1}$ with $u_0 = 0$ (stated without proof in Teschl, 2012, Section 3.1, proof of Lemma 3.3, p. 64, as corrected in the errata).
- Prove that $U^{-1} \exp(\alpha I + N) U = e^\alpha I + e^\alpha N$, using the [exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md) (stated without proof in Teschl, 2012, Section 3.1, proof of Lemma 3.3, p. 64).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, AMS, 2012, Section 3.1, Lemma 3.3 and its proof, p. 64, and Problem 3.6, p. 66 (definition of the Stirling numbers of the first kind).
- Gerald Teschl, [*Errata to Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/errata.pdf), updated October 2, 2026, entries for pages 62 and 64; read in the copy with SHA-256 8f59481862eed68fb393d1a5a30e6be725ce441488134d439ac6571b0ba18b17, alongside the author's preliminary version of the book with SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e.
