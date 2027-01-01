# Stability criteria for autonomous linear systems

Let $A \in \mathbb C^{n \times n}$ ($n \ge 1$) and consider the autonomous linear system $\dot x = A x$ with solutions $x(t) = \exp(t A) x_0$ given by the [matrix exponential](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md). Call the system *stable* if every solution is bounded on $[0, \infty)$ and *asymptotically stable* if every solution satisfies $x(t) \to 0$ as $t \to \infty$. For an [eigenvalue](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) $\alpha$ of $A$, let its algebraic multiplicity be its multiplicity as a root of the [characteristic polynomial](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md) and its geometric multiplicity be the dimension of its [eigenspace](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md) $\ker(A - \alpha I)$. Then:

1. $\dot x = A x$ is stable if and only if every eigenvalue $\alpha_j$ of $A$ satisfies $\operatorname{Re} \alpha_j \le 0$ and every eigenvalue with $\operatorname{Re} \alpha_j = 0$ has equal algebraic and geometric multiplicities;
2. $\dot x = A x$ is asymptotically stable if and only if every eigenvalue $\alpha_j$ of $A$ satisfies $\operatorname{Re} \alpha_j < 0$.

## Depends on

- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Exponential of a complex square matrix](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)
- [Eigenspace of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Characteristic polynomial of an operator](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/characteristic-polynomial/characteristic-polynomial.md)

## Proof depends on

- [Jordan block](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/jordan-block.md)
- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md)
- [Exponential of a time-scaled Jordan block](../one-parameter-groups-of-matrices/exponential-of-a-jordan-block.md)
- [Decaying solutions of a constant linear system](../one-parameter-groups-of-matrices/decaying-solutions-of-a-constant-linear-system.md)
- [Bounded solutions of a constant linear system](../one-parameter-groups-of-matrices/bounded-solutions-of-a-constant-linear-system.md)
- [Jordan normal form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md)
- [Dimension of a maximal generalized eigenspace](../../../LinearAlgebra/eigenvalues-and-canonical-forms/generalized-eigenspaces-and-nilpotent-endomorphisms/dimension-of-a-maximal-generalized-eigenspace.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), Graduate Studies in Mathematics 140, AMS, 2012, Section 3.2, Theorem 3.4 and Corollaries 3.5–3.6, p. 71.
- Gerald Teschl, [*Errata to Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/errata.pdf), updated October 2, 2026, entry for page 62; read in the copy with SHA-256 8f59481862eed68fb393d1a5a30e6be725ce441488134d439ac6571b0ba18b17, alongside the author's preliminary version of the book with SHA-256 362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e.
