# Existence of matrix logarithms

Let $n \ge 1$ and let $A \in \mathbb{C}^{n \times n}$. For $B \in \mathbb{C}^{n \times n}$ write $\exp(B) = \sum_{k \ge 0} B^k / k!$ for the matrix exponential; a matrix $B \in \mathbb{C}^{n \times n}$ with $\exp(B) = A$ is called a logarithm of $A$, and a real logarithm if moreover $B \in \mathbb{R}^{n \times n}$.

1. $A$ has a logarithm if and only if $\det A \ne 0$.
2. If $A \in \mathbb{R}^{n \times n}$ and every [eigenvalue](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) of $A$ (acting on $\mathbb{C}^n$) that is a real number is positive, then $A$ has a real logarithm.
3. If $A \in \mathbb{R}^{n \times n}$ and $\det A \ne 0$, then $A^2$ has a real logarithm.

## Depends on

- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), Lemma 3.34 and the definition (3.200) of a matrix logarithm, §3.8, p. 108, in the
  [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf).
