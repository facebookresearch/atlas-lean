# Existence of matrix logarithms

Let $n \ge 1$ and let $A \in \mathbb{C}^{n \times n}$. For $B \in \mathbb{C}^{n \times n}$ write $\exp(B) = \sum_{k \ge 0} B^k / k!$ for the matrix exponential; a matrix $B \in \mathbb{C}^{n \times n}$ with $\exp(B) = A$ is called a logarithm of $A$, and a real logarithm if moreover $B \in \mathbb{R}^{n \times n}$.

1. $A$ has a logarithm if and only if $\det A \ne 0$.
2. If $A \in \mathbb{R}^{n \times n}$ and every eigenvalue of $A$ (acting on $\mathbb{C}^n$) that is a real number is positive, then $A$ has a real logarithm.
3. If $A \in \mathbb{R}^{n \times n}$ and $\det A \ne 0$, then $A^2$ has a real logarithm.

## Depends on

- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md): the matrix exponential is the sum of the series with terms $X^k/k!$.
- [Leibniz formula for the determinant](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md): the determinant of $A$.

## Proof depends on

- [Determinant of the matrix exponential](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/matrix-det-exp-eq-exp-trace.md): identity (3.23) rules out singular exponentials.
- [Jordan normal form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md): the block reduction in (3.202).
- [Real Jordan form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/real-jordan-form.md): the real-block construction on pp. 108–109.

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §3.8, (3.200) and Lemma 3.34, pp. 108–109. The claim about a real logarithm of $A^2$ is read under the standing assumption $\det A\ne0$ on p. 108, made explicit in item 3 here.
