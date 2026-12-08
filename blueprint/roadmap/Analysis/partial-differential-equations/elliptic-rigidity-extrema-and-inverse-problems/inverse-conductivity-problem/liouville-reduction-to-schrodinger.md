# Liouville reduction from conductivity to the Schrödinger equation

For a smooth strictly positive conductivity $\gamma \in C^2(\overline{\Omega})$, the substitution $v = \gamma^{1/2} u$ transforms $\nabla \cdot (\gamma \nabla u) = 0$ into the Schrödinger equation $(-\Delta + q) v = 0$ with potential $q = \gamma^{-1/2} \Delta(\gamma^{1/2})$ and relates $\Lambda_\gamma$ explicitly to $\Lambda_q$.

**Theorem.** Let $d \ge 2$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with $C^2$ boundary, and let $\gamma \in C^2(\overline{\Omega})$ satisfy $\gamma(x) \ge \gamma_{\min} > 0$ on $\overline{\Omega}$. Set

$$
q := \frac{\Delta(\gamma^{1/2})}{\gamma^{1/2}} \in C(\overline{\Omega}).
$$

1. **Equation equivalence:** A function $u \in H^1(\Omega)$ is a weak solution of $\nabla \cdot (\gamma \nabla u) = 0$ in $\Omega$ if and only if $v := \gamma^{1/2} u \in H^1(\Omega)$ is a weak solution of $(-\Delta + q) v = 0$ in $\Omega$. Moreover, $0$ is not a Dirichlet eigenvalue of $-\Delta + q$ on $\Omega$.
2. **Dirichlet-to-Neumann map transformation:** The Schrödinger Dirichlet-to-Neumann map $\Lambda_q : H^{1/2}(\partial\Omega) \to H^{-1/2}(\partial\Omega)$, sending $g$ to $(\partial_\nu v_g)|_{\partial\Omega}$ where $(-\Delta + q) v_g = 0$ and $v_g|_{\partial\Omega} = g$, is uniquely determined by $\Lambda_\gamma$, $\gamma|_{\partial\Omega}$, and $(\partial_\nu \gamma)|_{\partial\Omega}$ through

$$
\Lambda_q(g) = \gamma^{-1/2} \Lambda_\gamma\bigl(\gamma^{-1/2} g\bigr) + \frac{1}{2} \gamma^{-1} (\partial_\nu \gamma)\, g \qquad \bigl(g \in H^{1/2}(\partial\Omega)\bigr).
$$

**Proof.** Compute $\Delta(\gamma^{1/2} u) = u \Delta(\gamma^{1/2}) + 2 \nabla(\gamma^{1/2}) \cdot \nabla u + \gamma^{1/2} \Delta u = q \gamma^{1/2} u + \gamma^{-1/2} \nabla \cdot (\gamma \nabla u)$, establishing the equivalence in the weak sense. If $v \in H_0^1(\Omega)$ solves $(-\Delta + q) v = 0$, then $u = \gamma^{-1/2} v \in H_0^1(\Omega)$ solves $\nabla \cdot (\gamma \nabla u) = 0$, forcing $u = 0$ and hence $v = 0$, so $0$ is not a Dirichlet eigenvalue. Differentiating $v = \gamma^{1/2} u$ along the outward normal $\nu$ at $\partial\Omega$ yields $\partial_\nu v = \gamma^{1/2} \partial_\nu u + \frac{1}{2}\gamma^{-1/2}(\partial_\nu \gamma) u = \gamma^{-1/2}(\gamma \partial_\nu u) + \frac{1}{2}\gamma^{-1}(\partial_\nu \gamma) v$, giving (2) in $H^{-1/2}(\partial\Omega)$.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)

## Proof depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)

## Sources

- J. Sylvester and G. Uhlmann, [*A global uniqueness theorem for an inverse boundary value problem*](https://doi.org/10.2307/1971291), Ann. of Math. 125(1) (1987), 153–169: Section 0.
- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 3.1.
