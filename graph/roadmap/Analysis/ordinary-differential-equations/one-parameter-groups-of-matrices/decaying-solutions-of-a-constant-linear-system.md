# Decaying solutions of a constant linear system

Let $A \in \mathbb C^{n \times n}$ with $n \ge 1$, and let $I$ be the $n \times n$ identity matrix. For each [eigenvalue](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md) $\alpha$ of $A$, its generalized eigenspace is $G_\alpha = \ker (A - \alpha I)^n \subseteq \mathbb C^n$. Let $E^s$ be the sum of the spaces $G_\alpha$ over the eigenvalues $\alpha$ of $A$ with $\operatorname{Re} \alpha < 0$; it is $\{0\}$ when $A$ has no such eigenvalue.

For $x_0 \in \mathbb C^n$, the solution $x(t) = \exp(t A) x_0$ of $\dot x = A x$, given by the [matrix exponential](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md), satisfies $\|x(t)\| \to 0$ as $t \to \infty$ for the Euclidean norm $\|\cdot\|$ if and only if $x_0 \in E^s$.

## Depends on

- [Eigenvalues of a linear map](../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenvalues.md)
- [Exponential of a complex square matrix](../../complex-analysis/differential-equations-in-the-complex-domain/matrix-exponential.md)

## Proof depends on

- [Jordan normal form](../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/jordan-and-real-jordan-normal-forms/jordan-normal-form/exists-jordan-normal-form-of-splits.md)
- [Intertwining passes to the exponential](../../../LinearAlgebra/determinants-and-matrix-identities/matrix-exponential/exp-mul-eq-mul-exp-of-mul-eq.md)
- [Exponential of a time-scaled Jordan block](exponential-of-a-jordan-block.md)

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, AMS, 2012, Section 3.2, Theorem 3.4 and the discussion before it, pp. 70–71 (stated there without proof).
