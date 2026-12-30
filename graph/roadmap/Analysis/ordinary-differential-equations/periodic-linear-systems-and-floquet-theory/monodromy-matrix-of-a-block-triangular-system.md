# Monodromy matrix of a block triangular periodic system

Let $n,m\ge1$, and let $A_{11}:\mathbb R\to\mathbb R^{n\times n}$, $A_{21}:\mathbb R\to\mathbb R^{m\times n}$ and $A_{22}:\mathbb R\to\mathbb R^{m\times m}$ be continuous. Put

$$
A(t)=\begin{pmatrix}A_{11}(t)&0\\A_{21}(t)&A_{22}(t)\end{pmatrix}.
$$

For $t_0\in\mathbb R$ let $\Pi$, $\Pi_1$ and $\Pi_2$ be the principal matrix solutions at $t_0$ of $\dot x=A(t)x$, $\dot y=A_{11}(t)y$ and $\dot z=A_{22}(t)z$. Then

$$
\Pi(t,t_0)=\begin{pmatrix}\Pi_1(t,t_0)&0\\ \Pi_{21}(t,t_0)&\Pi_2(t,t_0)\end{pmatrix},\qquad
\Pi_{21}(t,t_0)=\int_{t_0}^t\Pi_2(t,s)\,A_{21}(s)\,\Pi_1(s,t_0)\,ds .
$$

If the three functions are $T$-periodic with $T>0$, then the characteristic polynomial of the monodromy matrix $\Pi(t_0+T,t_0)$ is the product of those of $\Pi_1(t_0+T,t_0)$ and $\Pi_2(t_0+T,t_0)$. So the Floquet multipliers of $\dot x=A(t)x$, counted with multiplicity, are those of the two diagonal systems together, and the spectral radius of its monodromy matrix is the larger one of the two spectral radii.

## Depends on

- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md)
- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md)

## Proof depends on

- [Variation of constants for time-varying linear systems](../linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md), for $\Pi_{21}$
- [The characteristic polynomial of an endomorphism with an invariant submodule](../../../LinearAlgebra/eigenvalues-and-canonical-forms/characteristic-polynomials-traces-and-newton-identities/characteristic-polynomials-and-the-cayley-hamilt/charpoly-eq-charpoly-restrict-mul-charpo.md)

## Expansion

Look for the statement in a textbook on linear periodic systems and cite it with an exact locator.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in Mathematics 140, American Mathematical Society, 2012, §3.6: background, for periodic linear systems and their monodromy matrix.
- The statement and its proof are derived here.
