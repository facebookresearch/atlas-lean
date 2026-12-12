# Nondegenerate phase functions and local parametrization of conic Lagrangians

A phase function $\varphi(x, \theta)$ on a conic open set $\Gamma \subseteq U \times (\mathbb{R}^N \setminus \{0\})$ is nondegenerate if the differentials of $\partial_{\theta_j}\varphi$ are linearly independent on $C_\varphi = \{\nabla_\theta \varphi = 0\}$. Nondegenerate phases locally parametrize precisely the conic Lagrangian submanifolds of $T^*U \setminus 0$.

**Definition.** A phase function $\varphi \in C^\infty(\Gamma; \mathbb{R})$ (positively homogeneous of degree $1$ in $\theta$, with $d_{x,\theta}\varphi \neq 0$ on $\Gamma$) is nondegenerate on $\Gamma$ if at every $(x, \theta) \in C_\varphi$ (where $\nabla_\theta \varphi(x, \theta) = 0$), the $N$ differentials

$$
d_{x,\theta}\!\left(\frac{\partial \varphi}{\partial \theta_1}\right), \dots, d_{x,\theta}\!\left(\frac{\partial \varphi}{\partial \theta_N}\right)
$$

are linearly independent (equivalently, the $N \times (n + N)$ matrix $(\varphi''_{\theta x}, \varphi''_{\theta\theta})$ has full rank $N$ on $C_\varphi$).

**Theorem (Local parametrization).**

1. If $\varphi$ is nondegenerate on $\Gamma$, then $C_\varphi$ is a smooth conic $n$-dimensional submanifold of $\Gamma$, and the map $\iota_\varphi \colon C_\varphi \to T^*U \setminus 0$ defined by $\iota_\varphi(x, \theta) = (x, \nabla_x \varphi(x, \theta))$ is a Lagrangian immersion whose image $\Lambda_\varphi = \iota_\varphi(C_\varphi)$ is locally an embedded conic Lagrangian submanifold of $T^*U \setminus 0$.
2. Conversely, for every conic Lagrangian submanifold $\Lambda \subseteq T^*X \setminus 0$ and every $\rho_0 \in \Lambda$, there exist a local coordinate neighborhood $U$ and a nondegenerate phase function $\varphi(x, \theta)$ parametrizing a conic neighborhood of $\rho_0$ in $\Lambda$ (in particular, via a generating function $H(\xi)$ in coordinates where $\Lambda$ projects diffeomorphically to the fiber $\xi$).

## Depends on

- [Conic Lagrangian submanifolds of $T^*X \setminus 0$](conic-lagrangian-submanifolds-of-cotangent-bundle.md)
- [Phase functions and oscillatory integrals](../../distributions/oscillatory-integrals-and-kernels/phase-function-and-oscillatory-integral.md)

## Proof depends on

- [Conic Lagrangian submanifolds of $T^*X \setminus 0$](conic-lagrangian-submanifolds-of-cotangent-bundle.md)
- [Phase functions and oscillatory integrals](../../distributions/oscillatory-integrals-and-kernels/phase-function-and-oscillatory-integral.md)
- [Darboux's theorem](../../../Geometry/differential-geometry/differentiable-manifolds/symplectic-and-contact-geometry/darboux-s-theorem/darboux.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Section 21.2 and Theorem 21.2.16, [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
- Lars Hörmander, "Fourier integral operators. I", *Acta Mathematica* **127** (1971), 79–183, Theorem 3.1.3 and Section 3.1, [DOI: 10.1007/bf02392052](https://doi.org/10.1007/bf02392052).
