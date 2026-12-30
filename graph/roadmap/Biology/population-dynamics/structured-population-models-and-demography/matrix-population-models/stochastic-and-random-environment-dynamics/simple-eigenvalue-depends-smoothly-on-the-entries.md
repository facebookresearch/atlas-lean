# A simple eigenvalue depends smoothly on the matrix entries

Let $n\ge1$, let $A$ be a complex $n\times n$ matrix and $\lambda$ a [simple eigenvalue](../is-simple-eigenvalue.md) of $A$. There are open neighbourhoods $U$ of $A$ in the space of complex $n\times n$ matrices and $V$ of $\lambda$ in $\mathbb C$, with $V$ a disc centred at $\lambda$, and a function $\Lambda\colon U\to V$ with $\Lambda(A)=\lambda$ such that:

1. for every $B\in U$, $\Lambda(B)$ is the only eigenvalue of $B$ in $V$, and it is a simple eigenvalue of $B$;
2. $\Lambda$ is infinitely differentiable as a function of the real and imaginary parts of the entries, and complex differentiable in each entry;
3. if $A$ and $\lambda$ are real, then $\Lambda(B)$ is real for every real matrix $B\in U$.

## Depends on

- [Is Simple Eigenvalue](../is-simple-eigenvalue.md)

## Proof depends on

- [Implicit function theorem](../../../../../Analysis/real-functions/multivariable-calculus/inverse-and-implicit-functions/implicit-function-theorem.md)

## Expansion

A good expansion applies the implicit function theorem to the characteristic polynomial, as a function of the real and imaginary parts of the entries and of the root, and gets complex differentiability from the holomorphy of the polynomial.

## Sources

- ATLAS, [Is Simple Eigenvalue](../is-simple-eigenvalue.md), for the definition. The form given here and its proof are derived here.
- J. R. Magnus, "On differentiating eigenvalues and eigenvectors", *Econometric Theory* 1 (1985), 179–191, Theorem 2, eq. (17) (not read; unverified), for the differentiability of a simple eigenvalue.
