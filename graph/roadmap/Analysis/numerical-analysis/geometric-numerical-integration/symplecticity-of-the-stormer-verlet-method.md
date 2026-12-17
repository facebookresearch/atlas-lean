# Symplecticity of the Störmer–Verlet method

Let $M$ be a symmetric positive definite $d \times d$ matrix, let $U : \mathbb{R}^d \to \mathbb{R}$ be twice continuously differentiable, and let $\Phi_h : (p_n, q_n) \mapsto (p_{n+1}, q_{n+1})$ be the [Störmer–Verlet method](stormer-verlet-method.md) for the Hamiltonian system of $H(p, q) = \tfrac12 p^{\mathsf T} M^{-1} p + U(q)$, written in the variables $(p, q)$. Then for every step $h \in \mathbb{R}$ and every $(p, q) \in \mathbb{R}^{2d}$,

$$\Phi_h'(p, q)^{\mathsf T}\, J\, \Phi_h'(p, q) = J, \qquad J = \begin{pmatrix} 0 & I \\ -I & 0 \end{pmatrix},$$

that is, $\Phi_h$ is a symplectic map, as the exact flow of a Hamiltonian system is. Mathlib's matrix `Matrix.J` is $\begin{pmatrix} 0 & -I \\ I & 0 \end{pmatrix} = -J$, and its `symplecticGroup` is defined by $A\, \mathtt{J}\, A^{\mathsf T} = \mathtt{J}$; since that group is closed under transposition ([SymplecticGroup.mem_iff'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/SymplecticGroup.lean#L186 "SymplecticGroup.mem_iff'")), the identity above says exactly that $\Phi_h'(p, q)$ lies in it.

The method is the composition of the half kick $(p, q) \mapsto (p - \tfrac h2 \nabla U(q), q)$, the drift $(p, q) \mapsto (p, q + h M^{-1} p)$ and a second half kick. Each has a derivative of the form $\begin{pmatrix} I & S \\ 0 & I \end{pmatrix}$ or $\begin{pmatrix} I & 0 \\ S & I \end{pmatrix}$ with $S$ symmetric (the Hessian of $U$, or $M^{-1}$, times a scalar), and such matrices satisfy the identity, which is preserved under products.

## Depends on

- [Störmer–Verlet method](stormer-verlet-method.md)

## Proof depends on

## Related topics

- [Symplectic Runge–Kutta methods](symplectic-runge-kutta-methods.md)
- [Symplectic matrices have determinant one](../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-special-matrices/determinant-of-symplectic-matrices/README.md): so the numerical flow preserves volume.

## Sources

- E. Hairer, C. Lubich and G. Wanner, Geometric numerical integration illustrated by the Störmer–Verlet method, *Acta Numerica* 12 (2003) 399–450, author version in the HAL open archive (hal-04957214v1), Section 2.2: Hamiltonian systems (2.7) with the Hamiltonian (2.8), the symplecticity condition (2.9) and its numerical version (2.11), and Theorem 2.2 with its first proof, as a composition of the symplectic Euler method (2.12) and its adjoint. The source states the theorem for general Hamiltonians and the implicit form (2.10); the separable case, in which the method is explicit and defined for every step, is stated here. <https://hal.science/hal-04957214>
