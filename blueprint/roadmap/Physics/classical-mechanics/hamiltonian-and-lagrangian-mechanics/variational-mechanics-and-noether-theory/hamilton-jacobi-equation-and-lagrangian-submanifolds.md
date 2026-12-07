# Geometric Hamilton–Jacobi theorem

A $C^2$ solution $S(q, t)$ of the Hamilton–Jacobi PDE reduces Hamilton's equations on $T^*Q$ to a first-order vector field on $Q$ whose lifted orbits lie inside the Lagrangian graphs $\operatorname{im}(d_q S(\cdot, t))$.

Let $Q$ be a smooth $n$-manifold ($n \ge 1$), let $I \subseteq \mathbb{R}$ be an open interval, and let $H \in C^2(T^*Q \times I)$ be a time-dependent Hamiltonian with Hamiltonian vector field $X_H$ on $T^*Q$. Given $S \in C^2(Q \times I)$, write $d_q S_t : Q \to T^*Q$ for the exterior derivative with respect to $q$ at fixed $t \in I$, and define the projected time-dependent vector field $X_H^{d_q S}$ on $Q$ by

$$
X_H^{d_q S}(q, t) = T\pi_Q\!\left( X_H(d_q S_t(q), t) \right) \in T_q Q.
$$

In canonical local coordinates $(q^i, p_i)$, its components are

$$
\left(X_H^{d_q S}\right)^i(q, t) = \frac{\partial H}{\partial p_i}\!\left(q, \frac{\partial S}{\partial q}(q, t), t\right).
$$

**Theorem (Geometric Hamilton–Jacobi theorem).** Assume $Q$ is connected and $S \in C^2(Q \times I)$. The following two conditions are equivalent:

1. For every open subinterval $J \subseteq I$ and every $C^1$ curve $q : J \to Q$ satisfying $\dot q(t) = X_H^{d_q S}(q(t), t)$, the lifted curve $c(t) = d_q S_t(q(t))$ in $T^*Q$ is an integral curve of $X_H$ (solving Hamilton's equations).
2. The spatial exterior derivative of $\partial_t S + H \circ d_q S$ vanishes identically on $Q \times I$; equivalently, there exists a continuous function $c : I \to \mathbb{R}$ such that

$$
\frac{\partial S}{\partial t}(q, t) + H(q, d_q S_t(q), t) = c(t) \qquad \text{for all } (q, t) \in Q \times I.
$$

Subtracting $\int_{t_0}^t c(s)\,ds$ from $S$ normalizes $c \equiv 0$ (the classical Hamilton–Jacobi PDE) without changing $d_q S_t$. Each graph $\Lambda_t = \operatorname{im}(d_q S_t) \subset T^*Q$ is a Lagrangian submanifold because $(d_q S_t)^* \omega_0 = -d(d_q S_t) = 0$. This theorem treats classical $C^2$ solutions; past caustic formation where characteristics cross, global solutions require weak (viscosity) formulations.

## Depends on

- [Equivalence of Euler–Lagrange and Hamiltonian dynamics](euler-lagrange-hamilton-equivalence.md)
- [Liouville's theorem for Hamiltonian flows](../liouville-theorem-for-hamiltonian-flows.md)

## Proof depends on

- [Equivalence of Euler–Lagrange and Hamiltonian dynamics](euler-lagrange-hamilton-equivalence.md)

## Sources

- R. Abraham and J. E. Marsden, *Foundations of Mechanics*, 2nd ed., Addison-Wesley / AMS Chelsea Publishing, 1978. https://doi.org/10.1090/chel/364, Chapter 5, §5.2, Theorem 5.2.18, p. 390 (time-dependent Hamilton–Jacobi theorem).
- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in Mathematics 60, Springer, 1989. https://doi.org/10.1007/978-1-4757-2063-1, Chapter 9, §§46–47 (Hamilton–Jacobi equation, generating functions, and characteristics).
