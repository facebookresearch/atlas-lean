# Monodromy matrix, Floquet multipliers and Floquet exponents

Let $n \ge 1$ and $T > 0$, and let $A : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous and $T$-periodic, $A(t + T) = A(t)$ for every $t \in \mathbb{R}$. For $t_0 \in \mathbb{R}$ let $\Pi(\cdot, t_0) : \mathbb{R} \to \mathbb{R}^{n \times n}$ be the principal matrix solution of $\dot x = A(t) x$ at $t_0$, the solution of $\partial_t \Pi(t, t_0) = A(t)\, \Pi(t, t_0)$ with $\Pi(t_0, t_0) = I$, so that $t \mapsto \Pi(t, t_0) x_0$ is the solution with value $x_0$ at $t_0$.

- The **monodromy matrix** at $t_0$ is $M(t_0) = \Pi(t_0 + T, t_0)$, the principal matrix solution after one period.
- The **Floquet multipliers** (characteristic multipliers) of the system at $t_0$ are the eigenvalues $\rho_j$ of $M(t_0)$, as a matrix acting on $\mathbb{C}^n$.
- Let $Q : \mathbb{R} \to \mathbb{C}^{n \times n}$ satisfy $\exp(T Q(s)) = M(s)$ and $Q(s + T) = Q(s)$ for every $s \in \mathbb{R}$, where $\exp$ is the matrix exponential $\exp(B) = \sum_{k \ge 0} B^k / k!$. The **Floquet exponents** (characteristic exponents) of the system at $t_0$, for this choice of $Q$, are the eigenvalues $\gamma_j$ of $Q(t_0)$.

## Depends on

- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): the principal matrix solution $\Pi(\cdot, t_0)$.
- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/exponential-of-a-matrix/commuting-matrix-exponentials/exponential-product-law.md): the matrix exponential is the sum of the series with terms $X^k/k!$.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), the monodromy matrix (3.119) on p. 91, the matrices $Q(t_0)$ of (3.121) on p. 91, and the paragraph naming Floquet multipliers and Floquet exponents on p. 93, §3.6, in the
  [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf).
