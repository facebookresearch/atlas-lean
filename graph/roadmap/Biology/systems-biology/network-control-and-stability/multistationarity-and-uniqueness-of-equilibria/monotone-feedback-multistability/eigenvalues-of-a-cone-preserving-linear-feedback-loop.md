# Eigenvalues of the positive feedback loop of a cone-preserving linear system

Let $K\subset\mathbb R^n$ be a [positivity cone](is-positivity-cone.md), let $A$ be a real $n\times n$ matrix whose eigenvalues all have negative real part and with $e^{tA}K\subseteq K$ for all $t\ge0$, let $b\in K$, and let $c\colon\mathbb R^n\to\mathbb R$ be a linear form with $c\ge0$ on $K$. Let $\kappa=-c\,A^{-1}b$ and $M=A+bc$. Then $\kappa\ge0$, and

- if $\kappa<1$, then all eigenvalues of $M$ have negative real part;
- if $\kappa=1$, then $\det M=0$;
- if $\kappa>1$, then $M$ has a positive eigenvalue with an eigenvector in $K$.

The eigenvalues of $M$ that are not eigenvalues of $A$ are the solutions of $c(z-A)^{-1}b=1$, and $\kappa$ is the value at $z=0$ of this transfer function.

## Depends on

- [Is Positivity Cone](is-positivity-cone.md)

## Proof depends on

- [Multiplicative matrix determinant lemma for invertible matrices](../../../../../LinearAlgebra/determinants-and-matrix-identities/block-determinants-and-schur-complements/matrix-determinant-lemma/det-add-vec-mul-vec-of-is-unit-det.md)
- [Laplace transform of the matrix exponential and of the state of a linear system](../../../../../Analysis/control-theory/realization-theory/laplace-transform-of-the-state-of-a-linear-system.md), for $(z-A)^{-1}=\int_0^\infty e^{-zt}e^{tA}\,dt$ when $\operatorname{Re}z\ge0$
- [Intermediate value theorem](../../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md), for a positive solution of $c(z-A)^{-1}b=1$ when $\kappa>1$

## Expansion

- Source check: compare with the small-gain argument in the source below.

## Sources

- D. Angeli and E. D. Sontag, *Multi-stability in monotone input/output systems*, Systems & Control Letters 51 (2004), 185–202, <https://doi.org/10.1016/j.sysconle.2003.08.003>, for the stability of the equilibria of a positive feedback loop, as background. The statement in this form and its proof are derived here.
