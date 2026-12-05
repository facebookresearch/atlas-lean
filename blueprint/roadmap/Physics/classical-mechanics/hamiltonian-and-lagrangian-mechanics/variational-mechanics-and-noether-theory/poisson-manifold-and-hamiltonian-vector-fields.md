# Poisson manifolds and Hamiltonian vector fields

A Poisson manifold equips $C^\infty(P)$ with a skew-symmetric Lie bracket obeying the Leibniz rule, generalizing symplectic phase spaces to degenerate brackets such as Lie–Poisson structures.

A smooth **Poisson manifold** $(P, \{\cdot, \cdot\})$ is a finite-dimensional smooth manifold $P$ equipped with an $\mathbb{R}$-bilinear bracket $\{\cdot, \cdot\} : C^\infty(P) \times C^\infty(P) \to C^\infty(P)$ satisfying, for all $f, g, h \in C^\infty(P)$:

1. Skew-symmetry: $\{f, g\} = -\{g, f\}$.
2. Jacobi identity: $\{f, \{g, h\}\} + \{g, \{h, f\}\} + \{h, \{f, g\}\} = 0$.
3. Leibniz derivation rule: $\{fg, h\} = f\{g, h\} + \{f, h\}g$.

By the derivation property, there is a unique smooth bivector field $\Pi \in \Gamma(\Lambda^2 TP)$ such that $\{f, g\} = \Pi(df, dg)$, and the Jacobi identity is equivalent to the vanishing of the Schouten–Nijenhuis bracket $[\Pi, \Pi]_S = 0$. The bundle map $\Pi^\sharp : T^*P \to TP$ is defined by $\langle \beta, \Pi^\sharp(\alpha) \rangle = \Pi(\alpha, \beta)$ for $\alpha, \beta \in T^*_x P$.

For each smooth function $h \in C^\infty(P)$, the **Hamiltonian vector field** $X_h \in \mathfrak{X}(P)$ is defined by

$$
X_h(f) = \{f, h\} = \Pi(df, dh) \qquad (f \in C^\infty(P)),
$$

so that $\dot f = \{f, H\}$ along integral curves of $X_H$. Under the canonical bracket on $\mathbb{R}^{2n}$ (with $\omega_0 = \sum_i dq^i \wedge dp_i$),

$$
\{f, g\} = \sum_{i=1}^n \left( \frac{\partial f}{\partial q^i} \frac{\partial g}{\partial p_i} - \frac{\partial f}{\partial p_i} \frac{\partial g}{\partial q^i} \right),
$$

this recovers $\dot q^i = \partial_{p_i} H$ and $\dot p_i = -\partial_{q^i} H$ (note that authors adopting the opposite sign $\omega_0 = \sum_i dp_i \wedge dq^i$ reverse the sign of the bracket and of $X_h$). Under this sign convention, the Jacobi identity gives the Lie bracket identity

$$
[X_f, X_g] = -X_{\{f, g\}} \qquad \text{for all } f, g \in C^\infty(P).
$$

A smooth function $C \in C^\infty(P)$ is a **Casimir function** if $\{C, f\} = 0$ for every $f \in C^\infty(P)$, equivalently $X_C = 0$. When $\Pi^\sharp$ is an isomorphism at every point, $\Pi$ inverts to a closed nondegenerate $2$-form $\omega$ making $(P, \omega)$ a symplectic manifold.

## Depends on

- [Poisson bracket](../../../../Algebra/nonassociative-algebras/poisson-algebras-and-poisson-ideals/poisson-bracket.md)

## Proof depends on

None.

## Sources

- J. E. Marsden and T. S. Ratiu, *Introduction to Mechanics and Symmetry*, 2nd ed., Texts in Applied Mathematics 17, Springer, 1999. https://doi.org/10.1007/978-0-387-21792-5, Chapter 10, §§10.1–10.3 (Poisson manifolds, Hamiltonian vector fields, and Casimir functions).
- A. Weinstein, "The local structure of Poisson manifolds", *Journal of Differential Geometry* 18 (1983), 523–557. https://doi.org/10.4310/jdg/1214437787, §1 (Poisson bivectors, Schouten bracket, and Hamiltonian vector fields).
