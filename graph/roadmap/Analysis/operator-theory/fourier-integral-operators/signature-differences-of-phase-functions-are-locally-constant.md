# Signature differences of phase functions that parametrize the same Lagrangian are locally constant

Write $\operatorname{sgn}$ for the signature of a real symmetric matrix or quadratic form, the number of the positive minus the number of the negative squares in a diagonal form.

**Linear algebra.** Let $A$ and $S$ be symmetric real $n \times n$ matrices, $C$ a symmetric real $N \times N$ matrix and $B$ a real $n \times N$ matrix, such that the $N \times (n + N)$ matrix $(B^{\mathsf T}, C)$ has rank $N$. Let

$$
\lambda = \{ (x, A x + B \theta) : B^{\mathsf T} x + C \theta = 0 \} \subset \mathbb R^n \times \mathbb R^n ,
\qquad
Q_S = \begin{pmatrix} A - S & B \\ B^{\mathsf T} & C \end{pmatrix} .
$$

1. $\lambda$ is a Lagrangian subspace, and $q_S(x) = \langle x, \xi - S x \rangle$ for $(x, \xi) \in \lambda$ is a well-defined quadratic form on the projection of $\lambda$ to the first factor.
2. $\operatorname{sgn} Q_S = \operatorname{sgn} C + \operatorname{sgn} q_S$.
3. $Q_S$ is invertible if and only if $\lambda$ contains no $(x, S x)$ with $x \ne 0$.

**Phase functions.** Let $X$ be a smooth manifold of dimension $n$, let $\Lambda \subset T^* X \setminus 0$ be a conic Lagrangian submanifold and $\rho_0 \in \Lambda$. Let $\varphi(x, \theta)$, $\theta \in \mathbb R^N$, and $\psi(x, \theta')$, $\theta' \in \mathbb R^{N'}$, be [nondegenerate phase functions](nondegenerate-phase-functions-and-parametrization.md) that parametrize $\Lambda$ near $\rho_0$. For $\rho \in \Lambda$ near $\rho_0$ let $\sigma_\varphi(\rho)$ be the signature of $\varphi''_{\theta \theta}$ at the critical point of $\varphi$ that corresponds to $\rho$, and define $\sigma_\psi(\rho)$ in the same way. Then $\sigma_\varphi - \sigma_\psi$ is constant in a neighborhood of $\rho_0$, and it is congruent to $N - N'$ modulo $2$.

The functions $\sigma_\varphi$ and $\sigma_\psi$ themselves can jump.

## Depends on

- [Nondegenerate phase functions and local parametrization of conic Lagrangians](nondegenerate-phase-functions-and-parametrization.md)
- [Conic Lagrangian submanifolds of $T^*X \setminus 0$](conic-lagrangian-submanifolds-of-cotangent-bundle.md)

## Proof depends on

- [Nondegenerate phase functions and local parametrization of conic Lagrangians](nondegenerate-phase-functions-and-parametrization.md)
- [Sylvester's law of inertia](../../../LinearAlgebra/bilinear-and-quadratic-forms/sylvester-s-law-of-inertia/sylvester-law-of-inertia.md)

## Expansion

A good expansion proves the formula in item 2 with Schur complements, and applies it at each point of $\Lambda$ to the second derivatives of the two phase functions with one matrix $S$ whose graph is transversal to the tangent space of $\Lambda$ at $\rho_0$.

## Sources

- L. Hörmander, "Fourier integral operators. I", *Acta Mathematica* 127 (1971), 79–183, <https://doi.org/10.1007/bf02392052>, Sections 3.2–4.2 (not read; unverified), for the signature differences of phase functions.

The form given here and its proof are derived here.
