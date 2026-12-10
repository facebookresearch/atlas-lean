# Stability of Hill's equation from its discriminant

Let $T > 0$ and let $q : \mathbb{R} \to \mathbb{R}$ be continuous with $q(t + T) = q(t)$ for every $t \in \mathbb{R}$. Consider Hill's equation

$$
\ddot x(t) + q(t)\, x(t) = 0, \qquad t \in \mathbb{R},
$$

whose solutions are the twice differentiable functions $x : \mathbb{R} \to \mathbb{R}$ satisfying it at every $t$. Fix $t_0 \in \mathbb{R}$, let $c(\cdot, t_0)$ be the solution with $c(t_0, t_0) = 1$ and $\dot c(t_0, t_0) = 0$, and let $s(\cdot, t_0)$ be the solution with $s(t_0, t_0) = 0$ and $\dot s(t_0, t_0) = 1$, where the dot is the derivative in the first variable. The discriminant is half the trace of the monodromy matrix of the equivalent first-order system $\dot x = y$, $\dot y = -q(t) x$:

$$
\Delta = \frac{c(t_0 + T, t_0) + \dot s(t_0 + T, t_0)}{2}.
$$

Call Hill's equation stable if every solution is bounded on $[0, \infty)$. Then:

1. if $|\Delta| < 1$, Hill's equation is stable;
2. if $|\Delta| > 1$, Hill's equation is not stable: some solution is unbounded on $[0, \infty)$.

## Depends on

- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): the solutions $c(\cdot, t_0)$ and $s(\cdot, t_0)$ are the first row of the principal matrix solution of the first-order system.
- [Monodromy matrix, Floquet multipliers and Floquet exponents](monodromy-matrix-floquet-multipliers-and-floquet-exponents.md): the monodromy matrix.

## Proof depends on

- [Floquet's theorem](floquet-s-theorem.md)
- [Liouville's formula for the principal matrix solution](../linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md): the principal matrix solution of the first-order system has determinant $1$.

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), Theorem 3.19, §3.6, p. 95, with Hill's equation (3.129)–(3.131), the discriminant (3.135) and the definition of a stable periodic equation, pp. 93–95, in the
  [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf).

## Related topics

- [One-dimensional Bloch–Floquet theorem and band criterion](../../../Physics/quantum-mechanics/electronic-models-in-solids/bloch-and-floquet-band-theory/bloch-floquet-theorem-one-dimensional.md): the same monodromy analysis for a periodic Schrödinger equation, with the discriminant normalised as the full trace.
