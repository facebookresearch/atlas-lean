# Weak solvability of the isotropic conductivity Dirichlet problem

For a bounded strictly positive conductivity $\gamma \in L^\infty(\Omega)$ on a bounded Lipschitz domain $\Omega \subset \mathbb{R}^d$, the elliptic Dirichlet problem $\nabla \cdot (\gamma \nabla u) = 0$ with $u|_{\partial\Omega} = f \in H^{1/2}(\partial\Omega)$ has a unique weak solution $u \in H^1(\Omega)$ depending continuously on $f$.

**Theorem.** Let $d \ge 2$, let $\Omega \subset \mathbb{R}^d$ be a nonempty bounded connected open domain with Lipschitz boundary, and let $\gamma \in L^\infty(\Omega)$ satisfy the uniform ellipticity bounds $0 < \gamma_{\min} \le \gamma(x) \le \gamma_{\max} < \infty$ for a.e. $x \in \Omega$. Given any boundary voltage potential $f \in H^{1/2}(\partial\Omega)$ admitting a bounded right-inverse trace extension $F \in H^1(\Omega)$ with $F|_{\partial\Omega} = f$ and $\|F\|_{H^1(\Omega)} \le C_{\mathrm{tr}} \|f\|_{H^{1/2}(\partial\Omega)}$, there exists a unique weak solution $u \in H^1(\Omega)$ to

$$
\nabla \cdot (\gamma \nabla u) = 0 \text{ in } \Omega, \qquad u - F \in H_0^1(\Omega),
$$

meaning that $\int_\Omega \gamma(x) \nabla u(x) \cdot \nabla \varphi(x)\, dx = 0$ for all $\varphi \in H_0^1(\Omega)$. Moreover, $u$ is independent of the choice of extension $F$, uniquely minimizes the Dirichlet energy $\int_\Omega \gamma |\nabla v|^2\, dx$ over $\{v \in H^1(\Omega) : v|_{\partial\Omega} = f\}$, and satisfies $\|u\|_{H^1(\Omega)} \le C(\Omega, \gamma_{\min}, \gamma_{\max}) \|f\|_{H^{1/2}(\partial\Omega)}$.

**Proof sketch.** Writing $u = F + w$ with $w \in H_0^1(\Omega)$ reduces the PDE to the variational problem $B_\gamma(w, \varphi) = -\int_\Omega \gamma \nabla F \cdot \nabla \varphi\, dx$ for all $\varphi \in H_0^1(\Omega)$, where $B_\gamma(w, \varphi) := \int_\Omega \gamma \nabla w \cdot \nabla \varphi\, dx$ is bounded and coercive on $H_0^1(\Omega)$ by Poincaré's inequality and $\gamma \ge \gamma_{\min} > 0$. The Lax–Milgram theorem yields unique existence and continuous dependence on $F$ and hence on $f$; symmetry of $B_\gamma$ gives the energy minimization property.

## Expansion

Statement prerequisites:

- [Sobolev space $H^1(U)$](../../weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Sobolev space $H^1_0(U)$](../../weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Weak solution of a divergence-form elliptic equation](../../weak-solutions-of-elliptic-equations/is-weak-solution-on.md)

Proof prerequisites:

- [Sobolev space $H^1(U)$](../../weak-solutions-of-elliptic-equations/mem-h1-on.md)
- [Sobolev space $H^1_0(U)$](../../weak-solutions-of-elliptic-equations/mem-h10-on.md)
- [Dirichlet energy of a bilinear form and a load](../../weak-solutions-of-elliptic-equations/energy.md)
- [Dirichlet's principle](../../weak-solutions-of-elliptic-equations/is-min-on-energy-iff.md)
- [Poincaré-type bound gives coercivity](../../weak-solutions-of-elliptic-equations/is-coercive-gradient-form.md)

## Sources

- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 2.
- A. Kirsch, [*An Introduction to the Mathematical Theory of Inverse Problems*](https://doi.org/10.1007/978-3-030-63343-1), 3rd ed., Springer, 2021: Chapter 6.
