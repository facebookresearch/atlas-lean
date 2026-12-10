# Sylvester–Uhlmann global uniqueness for Calderón's problem in $d \ge 3$

In dimension $d \ge 3$, two strictly positive $C^\infty(\overline{\Omega})$ conductivities on a bounded smooth domain with identical Dirichlet-to-Neumann maps must be equal everywhere in $\Omega$.

**Theorem (Sylvester–Uhlmann, 1987).** Let $d \ge 3$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with $C^\infty$ boundary, and let $\gamma_1, \gamma_2 \in C^\infty(\overline{\Omega})$ be strictly positive real-valued conductivities. If $\Lambda_{\gamma_1} = \Lambda_{\gamma_2}$, then $\gamma_1(x) = \gamma_2(x)$ for every $x \in \overline{\Omega}$.

**Proof.** By boundary determination, $\Lambda_{\gamma_1} = \Lambda_{\gamma_2}$ implies $\gamma_1|_{\partial\Omega} = \gamma_2|_{\partial\Omega}$ and $(\partial_\nu \gamma_1)|_{\partial\Omega} = (\partial_\nu \gamma_2)|_{\partial\Omega}$. Setting $q_j := \gamma_j^{-1/2} \Delta(\gamma_j^{1/2}) \in C^\infty(\overline{\Omega})$, the Liouville reduction shows that $0$ is not a Dirichlet eigenvalue of $-\Delta + q_j$ and that $\Lambda_{q_1} = \Lambda_{q_2}$. By the Sylvester–Uhlmann Schrödinger uniqueness theorem in $d \ge 3$, $q_1 = q_2$ in $\Omega$. Writing $q := q_1 = q_2$, the difference $w := \gamma_1^{1/2} - \gamma_2^{1/2} \in C^\infty(\overline{\Omega}) \cap H_0^1(\Omega)$ satisfies $(-\Delta + q) w = 0$ in $\Omega$ with $w|_{\partial\Omega} = 0$. Since $0$ is not a Dirichlet eigenvalue of $-\Delta + q$, we conclude $w \equiv 0$, hence $\gamma_1 = \gamma_2$.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)

## Proof depends on

- [Boundary determination of conductivity and normal derivatives](boundary-determination-of-conductivity.md)
- [Liouville reduction from conductivity to the Schrödinger equation](liouville-reduction-to-schrodinger.md)
- [Sylvester–Uhlmann uniqueness for the Schrödinger potential in $d \ge 3$](sylvester-uhlmann-schrodinger-uniqueness.md)

## Sources

- J. Sylvester and G. Uhlmann, [*A global uniqueness theorem for an inverse boundary value problem*](https://doi.org/10.2307/1971291), Ann. of Math. 125(1) (1987), 153–169: Theorem 0.1.
- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 1, Theorem 1.1.
