# Eigenvalues and Jordan structure of the matrix exponential

Let $A \in \mathbb C^{n \times n}$ ($n \ge 1$) and let $\exp(A) = \sum_{k=0}^{\infty} A^k / k!$ be the [matrix exponential](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md). Then:

1. for every $\alpha \in \mathbb C$, every vector $u$ in the [eigenspace](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md) $\ker(A - \alpha I)$ satisfies $\exp(A) u = e^\alpha u$, and $\ker(\exp(A) - e^\alpha I) = \bigoplus_{k \in \mathbb Z} \ker(A - (\alpha + 2\pi i k) I)$;
2. every Jordan block of $A$ of size $m$ for eigenvalue $\alpha$ is mapped to a Jordan block of $\exp(A)$ of the same size $m$ for eigenvalue $e^\alpha$; in particular, the algebraic multiplicity (root multiplicity of the [characteristic polynomial](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)) and geometric multiplicity ($\dim \ker(\exp(A) - e^\alpha I)$) of $e^\alpha$ for $\exp(A)$ equal the sums of the respective multiplicities of all eigenvalues of $A$ differing from $\alpha$ by integer multiples of $2\pi i$.

## Depends on

- [Exponential of a complex square matrix](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)
- [Eigenspace of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Characteristic polynomial of an operator](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)

## Proof depends on

- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md)

## Expansion

- Prove that for a single nilpotent Jordan block $N \in \mathbb C^{m \times m}$ with superdiagonal entries $1$, the upper-triangular matrix $U_{j, k} = \frac{(j - 1)!}{(k - 1)!} s(k - 1, j - 1)$ built from signed Stirling numbers of the first kind $s(k, j)$ (defined by $x(x - 1) \cdots (x - k + 1) = \sum_{j=0}^k s(k, j) x^j$) is invertible with inverse $(U^{-1})_{j, k} = \frac{(j - 1)!}{(k - 1)!} S(k - 1, j - 1)$ (Teschl, 2012, Section 3.1, proof of Lemma 3.3, p. 64).
- Prove that the signed Stirling numbers of the first kind satisfy $\sum_{l = j + 1}^{k} \binom{l}{j} s(k, l) = k\, s(k - 1, j)$ for $0 \le j \le k - 1$ (used without proof in Teschl, 2012, Section 3.1, proof of Lemma 3.3, p. 64).
- Prove that $U^{-1} (\exp(N) - I) U = N$ (Teschl, 2012, Section 3.1, proof of Lemma 3.3, p. 64).
- Prove that $U^{-1} \exp(\alpha I + N) U = e^\alpha I + e^\alpha N$ (Teschl, 2012, Section 3.1, proof of Lemma 3.3, p. 64).
- Prove that for every nonzero scalar $c = e^\alpha \in \mathbb C \setminus \{0\}$, the matrix $c I + c N$ is similar to the Jordan block $c I + N$ via the diagonal matrix $\operatorname{diag}(1, c^{-1}, \dots, c^{-(m - 1)})$ (not covered in Teschl, 2012, Section 3.1, proof of Lemma 3.3, p. 64).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, AMS, 2012, Section 3.1, Lemma 3.3, p. 64, and Problem 3.6, p. 66.
