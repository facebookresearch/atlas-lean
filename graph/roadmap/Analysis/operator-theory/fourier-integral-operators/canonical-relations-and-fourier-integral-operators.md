# Homogeneous canonical relations and Fourier integral operators

Let $X$ and $Y$ be smooth manifolds of dimensions $n_X, n_Y \ge 1$. A homogeneous canonical relation $C \subseteq (T^*X \setminus 0) \times (T^*Y \setminus 0)$ is a closed conic submanifold whose twisted image $C'$ is conic Lagrangian in $T^*(X \times Y) \setminus 0$, and a Fourier integral operator of order $m$ associated to $C$ is an operator whose Schwartz kernel belongs to $I^m(X \times Y, C')$.

Equip $T^*X \times T^*Y$ with the difference symplectic form $\omega_X - \omega_Y = \pi_X^* \omega_X - \pi_Y^* \omega_Y$. Define the fiber-sign twist $(x, \xi; y, \eta) \mapsto (x, y; \xi, -\eta)$ and set

$$
C' = \{(x, y; \xi, -\eta) \in T^*(X \times Y) \setminus 0 : (x, \xi; y, \eta) \in C\}.
$$

A closed conic submanifold $C \subseteq (T^*X \setminus 0) \times (T^*Y \setminus 0)$ of dimension $n_X + n_Y$ is a homogeneous canonical relation if $C$ is Lagrangian for $\omega_X - \omega_Y$, equivalently $C'$ is a closed conic Lagrangian submanifold of $(T^*(X \times Y) \setminus 0, \omega_X + \omega_Y)$ (note that $C$ avoids both zero sections $(T^*X \setminus 0) \times 0_Y$ and $0_X \times (T^*Y \setminus 0)$).

The class $I^m(X, Y; C)$ of Fourier integral operators of order $m \in \mathbb{R}$ associated to $C$ consists of all continuous linear operators $A \colon C_c^\infty(Y) \to \mathcal{D}'(X)$ whose Schwartz kernel $K_A \in \mathcal{D}'(X \times Y)$ satisfies $K_A \in I^m(X \times Y, C')$. In particular, taking $X = Y$ and $C = \Delta(T^*X \setminus 0)$ recovers the pseudodifferential class $\Psi^m_{1,0}(X)$.

## Depends on

- [Lagrangian distributions $I^m(X, \Lambda)$](lagrangian-distributions.md)
- [Schwartz kernel theorem](../../distributions/oscillatory-integrals-and-kernels/schwartz-kernel-theorem.md)

## Proof depends on

- [Lagrangian distributions $I^m(X, \Lambda)$](lagrangian-distributions.md)
- [Schwartz kernel theorem](../../distributions/oscillatory-integrals-and-kernels/schwartz-kernel-theorem.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators IV: Fourier Integral Operators*, Classics in Mathematics, Springer, 2009, Section 25.2, [DOI: 10.1007/978-3-642-00136-9](https://doi.org/10.1007/978-3-642-00136-9).
- Lars Hörmander, "Fourier integral operators. I", *Acta Mathematica* **127** (1971), 79–183, Section 4.1, [DOI: 10.1007/bf02392052](https://doi.org/10.1007/bf02392052).
