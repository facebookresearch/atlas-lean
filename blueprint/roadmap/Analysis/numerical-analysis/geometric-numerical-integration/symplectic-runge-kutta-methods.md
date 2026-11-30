# Symplectic Runge–Kutta methods

Let $(A, b, c)$ be the tableau of an $s$-stage [Runge–Kutta method](../implicit-runge-kutta-methods/runge-kutta-method.md) with $b_i a_{ij} + b_j a_{ji} = b_i b_j$ for all $i, j$. Let $H : \mathbb{R}^{2d} \to \mathbb{R}$ be twice continuously differentiable, $J = \begin{pmatrix} 0 & I \\ -I & 0 \end{pmatrix}$, and consider the Hamiltonian system $y' = J^{-1} \nabla H(y)$, that is $\dot p = -\nabla_q H$, $\dot q = \nabla_p H$ for $y = (p, q)$. Fix a step $h$ and an open set $V \subseteq \mathbb{R}^{2d}$, and suppose that there are continuously differentiable maps $g_1, \dots, g_s : V \to \mathbb{R}^{2d}$ such that $(g_1(y_0), \dots, g_s(y_0))$ solves the stage equations for every $y_0 \in V$ (for instance the solution given by the implicit function theorem for $|h|$ small). Then the numerical flow $\Phi_h(y_0) = y_0 + h \sum_i b_i J^{-1} \nabla H(g_i(y_0))$ satisfies

$$\Phi_h'(y_0)^{\mathsf T} J\, \Phi_h'(y_0) = J \qquad \text{for all } y_0 \in V .$$

Differentiating the stage equations shows that $\Phi_h'(y_0)$ is the result of the same Runge–Kutta step applied to the Hamiltonian system together with its variational equation $\Psi' = J^{-1} \nabla^2 H(y)\, \Psi$, $\Psi(0) = I$. The entries of $\Psi^{\mathsf T} J \Psi$ are quadratic invariants of the combined system, so the [preservation of quadratic invariants](runge-kutta-methods-preserving-quadratic-invariants.md) gives the result. The Gauss methods, the implicit midpoint rule among them, are therefore symplectic.

## Depends on

- [Runge–Kutta method with a general Butcher tableau](../implicit-runge-kutta-methods/runge-kutta-method.md)

## Proof depends on

- [Runge–Kutta methods preserving quadratic invariants](runge-kutta-methods-preserving-quadratic-invariants.md)

## Related topics

- [Symplecticity of the Störmer–Verlet method](symplecticity-of-the-stormer-verlet-method.md): a symplectic partitioned method.

## Sources

- D. Cohen, *Geometric numerical integration*, course summaries, summer semester 2012, summary of Chapter 5: the definition of a symplectic one-step scheme, the condition $b_i a_{ij} + b_j a_{ji} = b_i b_j$ as sufficient for symplecticity with the proof idea through the variational equation and the quadratic invariant $\Psi^{\mathsf T} J \Psi$, and the Gauss collocation methods as examples. <https://www.math.chalmers.se/~cohend/Teach/GeoSS12/z5.pdf>
- E. Süli, *B6.1 Numerical Solution of Differential Equations I: Initial-value problems*, lecture notes, Mathematical Institute, University of Oxford, version of 25 February 2022, Section 6: Definition 19 and Lemma 5 (Hamiltonian systems $y' = J^{-1}DH(y)$), Definition 21 (symplectic maps), Definition 22 (symplectic one-step methods) and Theorem 23 (every Runge–Kutta method that preserves quadratic first integrals is symplectic). <https://people.maths.ox.ac.uk/suli/nsde.pdf>
- E. Hairer, C. Lubich and G. Wanner, Geometric numerical integration illustrated by the Störmer–Verlet method, *Acta Numerica* 12 (2003) 399–450, author version in the HAL open archive (hal-04957214v1), Section 3, the argument after Theorem 3.5 deriving symplecticity from the preservation of quadratic invariants of the variational equation. <https://hal.science/hal-04957214>
