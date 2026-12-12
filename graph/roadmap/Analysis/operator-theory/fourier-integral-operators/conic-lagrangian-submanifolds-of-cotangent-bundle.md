# Conic Lagrangian submanifolds of $T^*X \setminus 0$

Let $X$ be a smooth $n$-dimensional manifold ($n \ge 1$). A smooth submanifold $\Lambda \subseteq T^*X \setminus 0$ is a conic Lagrangian submanifold if it is invariant under positive fiber dilations, has dimension $n$, and pulls back the canonical symplectic form $\omega$ to zero (equivalently, pulls back the tautological $1$-form $\alpha$ to zero).

Precisely, $\Lambda \subseteq T^*X \setminus 0$ is a conic Lagrangian submanifold if:

1. $\Lambda$ is a smooth $n$-dimensional immersed (or embedded) submanifold of $T^*X \setminus 0$;
2. $\Lambda$ is conic: $(x, \xi) \in \Lambda \implies (x, t\xi) \in \Lambda$ for every $t > 0$; and
3. $i^* \omega = 0$, where $i \colon \Lambda \hookrightarrow T^*X$ is the inclusion (equivalently, $T_\rho \Lambda = (T_\rho \Lambda)^\omega$ is a maximal isotropic subspace at every $\rho \in \Lambda$).

**Equivalence with vanishing of $\alpha$.** Let $R = \sum_j \xi_j \partial_{\xi_j}$ be the radial Euler vector field on $T^*X$, which satisfies $\iota_R \omega = \alpha$ and lies tangent to every conic submanifold. Because $i^* \alpha = i^*(\iota_R \omega) = \iota_R(i^* \omega)$ and $d(i^* \alpha) = i^* \omega$, a conic $n$-dimensional submanifold $\Lambda \subseteq T^*X \setminus 0$ is Lagrangian if and only if

$$
i^* \alpha = 0.
$$

Canonical examples are the punctured conormal bundle $N^*Y \setminus 0$ of any smooth submanifold $Y \subseteq X$, and the twisted graph of any homogeneous symplectomorphism between conic open subsets of cotangent bundles.

## Depends on

- [Canonical symplectic structure and Hamilton vector fields on $T^*X$](canonical-symplectic-structure-on-cotangent-bundle.md)

## Proof depends on

- [Canonical symplectic structure and Hamilton vector fields on $T^*X$](canonical-symplectic-structure-on-cotangent-bundle.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators III: Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007, Section 21.2 (Proposition 21.2.1), [DOI: 10.1007/978-3-540-49938-1](https://doi.org/10.1007/978-3-540-49938-1).
- Lars Hörmander, "Fourier integral operators. I", *Acta Mathematica* **127** (1971), 79–183, Section 3.1, [DOI: 10.1007/bf02392052](https://doi.org/10.1007/bf02392052).
