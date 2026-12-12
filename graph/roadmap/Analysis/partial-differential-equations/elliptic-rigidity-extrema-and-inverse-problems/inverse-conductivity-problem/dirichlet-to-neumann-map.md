# Weak Dirichlet-to-Neumann map for electrical impedance tomography

The weak Dirichlet-to-Neumann (voltage-to-current) map $\Lambda_\gamma : H^{1/2}(\partial\Omega) \to H^{-1/2}(\partial\Omega)$ encodes all boundary current fluxes induced by boundary voltages for the conductivity equation $\nabla \cdot (\gamma \nabla u) = 0$.

Let $d \ge 2$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with Lipschitz boundary, and let $\gamma \in L^\infty(\Omega)$ satisfy $0 < \gamma_{\min} \le \gamma \le \gamma_{\max}$ a.e. in $\Omega$. For each $f \in H^{1/2}(\partial\Omega)$, let $u_f \in H^1(\Omega)$ be the unique weak solution of $\nabla \cdot (\gamma \nabla u_f) = 0$ with trace $u_f|_{\partial\Omega} = f$. The **weak Dirichlet-to-Neumann (DtN) map** $\Lambda_\gamma : H^{1/2}(\partial\Omega) \to H^{-1/2}(\partial\Omega)$ is the bounded linear operator defined via the duality pairing

$$
\langle \Lambda_\gamma f, g \rangle := \int_\Omega \gamma(x)\, \nabla u_f(x) \cdot \nabla v_g(x)\, dx \qquad \bigl(f, g \in H^{1/2}(\partial\Omega)\bigr),
$$

where $v_g \in H^1(\Omega)$ is any extension of $g$ satisfying $v_g|_{\partial\Omega} = g$. Because any two extensions of $g$ differ by an element of $H_0^1(\Omega)$ and $u_f$ is a weak solution, the integral is independent of the choice of $v_g$. When $\partial\Omega$, $\gamma$, and $f$ are sufficiently smooth, Green's first identity identifies $\Lambda_\gamma f = (\gamma \partial_\nu u_f)|_{\partial\Omega}$, where $\nu$ is the outward unit normal on $\partial\Omega$. **Calderón's inverse conductivity problem** asks whether $\Lambda_\gamma$ uniquely and stably determines $\gamma$ in $\Omega$.

## Depends on

- [Weak solvability of the isotropic conductivity Dirichlet problem](conductivity-equation-dirichlet-problem.md)

## Proof depends on

- [Weak solvability of the isotropic conductivity Dirichlet problem](conductivity-equation-dirichlet-problem.md)

## Sources

- J. Sylvester and G. Uhlmann, [*A global uniqueness theorem for an inverse boundary value problem*](https://doi.org/10.2307/1971291), Ann. of Math. 125(1) (1987), 153–169: Section 0.
- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 2.
