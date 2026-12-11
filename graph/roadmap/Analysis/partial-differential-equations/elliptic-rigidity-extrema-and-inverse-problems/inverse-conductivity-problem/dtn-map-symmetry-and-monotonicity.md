# Symmetry, positivity, and monotonicity of the Dirichlet-to-Neumann map

The weak Dirichlet-to-Neumann map $\Lambda_\gamma$ is bounded, symmetric, positive semidefinite with kernel equal to the constant boundary functions, and monotone in the conductivity $\gamma$ in the sense of quadratic forms.

**Lemma.** Let $d \ge 2$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with Lipschitz boundary, and let $\gamma, \gamma_1, \gamma_2 \in L^\infty(\Omega)$ be real-valued uniformly elliptic conductivities.

1. **Symmetry:** For all $f, g \in H^{1/2}(\partial\Omega)$, $\langle \Lambda_\gamma f, g \rangle = \langle \Lambda_\gamma g, f \rangle$.
2. **Positivity and kernel:** For every $f \in H^{1/2}(\partial\Omega)$, $\langle \Lambda_\gamma f, f \rangle = \int_\Omega \gamma |\nabla u_f|^2\, dx \ge 0$, with equality if and only if $f$ is constant on $\partial\Omega$; moreover, $\langle \Lambda_\gamma f, 1 \rangle = 0$ (conservation of current).
3. **Monotonicity:** If $\gamma_1(x) \le \gamma_2(x)$ for a.e. $x \in \Omega$, then $\langle \Lambda_{\gamma_1} f, f \rangle \le \langle \Lambda_{\gamma_2} f, f \rangle$ for every $f \in H^{1/2}(\partial\Omega)$.

**Proof.** Choosing $v_g = u_g$ (the weak solution for boundary datum $g$) gives $\langle \Lambda_\gamma f, g \rangle = \int_\Omega \gamma \nabla u_f \cdot \nabla u_g\, dx = \langle \Lambda_\gamma g, f \rangle$. Setting $g = f$ gives the nonnegative quadratic form, which vanishes iff $\nabla u_f = 0$ a.e. on the connected domain $\Omega$, i.e., iff $u_f$ (hence $f$) is constant; choosing $v_1 \equiv 1$ gives $\langle \Lambda_\gamma f, 1 \rangle = 0$. By Dirichlet's principle, $\langle \Lambda_{\gamma_1} f, f \rangle = \min_{v|_{\partial\Omega} = f} \int_\Omega \gamma_1 |\nabla v|^2\, dx \le \int_\Omega \gamma_1 |\nabla u_{2, f}|^2\, dx \le \int_\Omega \gamma_2 |\nabla u_{2, f}|^2\, dx = \langle \Lambda_{\gamma_2} f, f \rangle$.

## Depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)

## Proof depends on

- [Weak Dirichlet-to-Neumann map for electrical impedance tomography](dirichlet-to-neumann-map.md)
- [Dirichlet's principle](../../weak-solutions-of-elliptic-equations/is-min-on-energy-iff.md)

## Sources

- G. Alessandrini, [*Stable determination of conductivity by boundary measurements*](https://doi.org/10.1080/00036818808839730), Appl. Anal. 27(1–3) (1988), 153–172: Section 1.
- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 2.
