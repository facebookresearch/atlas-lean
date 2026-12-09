# Dynamic Hamilton–Jacobi duality for the Benamou–Brenier problem

The convex dual of the Benamou–Brenier fluid problem expresses $\frac{1}{2} W_2^2(\mu_0, \mu_1)$ as the supremum of $\int \phi_1\, d\mu_1 - \int \phi_0\, d\mu_0$ over smooth subsolutions of the Hamilton–Jacobi equation $\partial_t \phi + \frac{1}{2}|\nabla \phi|^2 \le 0$, connecting the Hopf–Lax semigroup directly to Kantorovich duality.

**Theorem.** Let $d \ge 1$ and let $\mu_0, \mu_1 \in \mathcal{P}_2(\mathbb{R}^d)$ be Borel probability measures with finite second moments. Then

$$
\frac{1}{2} W_2^2(\mu_0, \mu_1) = \sup \left\{ \int_{\mathbb{R}^d} \phi(1, y)\, d\mu_1(y) - \int_{\mathbb{R}^d} \phi(0, x)\, d\mu_0(x) : \phi \in C_b^1\bigl([0, 1] \times \mathbb{R}^d\bigr),\ \partial_t \phi + \frac{1}{2}|\nabla \phi|^2 \le 0 \right\}.
$$

Furthermore, for any bounded continuous initial potential $\phi_0 \in C_b(\mathbb{R}^d)$, the **Hopf–Lax semigroup**

$$
(Q_t \phi_0)(y) := \inf_{x \in \mathbb{R}^d} \left( \phi_0(x) + \frac{|x - y|^2}{2 t} \right) \qquad (t > 0,\ y \in \mathbb{R}^d)
$$

yields at $t = 1$ the exact quadratic $c$-transform $(Q_1 \phi_0)(y) = (-\phi_0)^c(y)$ for $c(x, y) = \frac{1}{2}|x - y|^2$, and solves $\partial_t(Q_t \phi_0) + \frac{1}{2}|\nabla Q_t \phi_0|^2 = 0$ in the viscosity sense.

**Proof.** For any smooth subsolution $\phi \in C_b^1([0, 1] \times \mathbb{R}^d)$ with $\partial_t \phi + \frac{1}{2}|\nabla \phi|^2 \le 0$ and any admissible $(\rho_t, v_t)$ solving $\partial_t \rho_t + \nabla \cdot (\rho_t v_t) = 0$ with endpoints $\mu_0, \mu_1$, integrating by parts gives

$$
\int \phi(1, \cdot)\, d\mu_1 - \int \phi(0, \cdot)\, d\mu_0 = \int_0^1 \int_{\mathbb{R}^d} \bigl(\partial_t \phi + \nabla \phi \cdot v_t\bigr)\, d\rho_t\, dt \le \int_0^1 \int_{\mathbb{R}^d} \frac{1}{2}|v_t|^2\, d\rho_t\, dt,
$$

since $\nabla \phi \cdot v_t \le \frac{1}{2}|\nabla \phi|^2 + \frac{1}{2}|v_t|^2 \le -\partial_t \phi + \frac{1}{2}|v_t|^2$. Taking the infimum over $(\rho_t, v_t)$ and applying the Benamou–Brenier theorem proves $\sup \le \frac{1}{2} W_2^2(\mu_0, \mu_1)$. Conversely, for any bounded continuous pair $(\phi_0, \phi_1)$ with $\phi_1(y) - \phi_0(x) \le \frac{1}{2}|x - y|^2$, smoothing the Hopf–Lax viscosity solution $Q_t \phi_0$ (which satisfies $Q_1 \phi_0 \ge \phi_1$) produces smooth subsolutions approaching $\int \phi_1\, d\mu_1 - \int \phi_0\, d\mu_0$, so Kantorovich duality closes the equality.

## Depends on

- [Benamou–Brenier dynamic fluid formulation of $W_2^2$](benamou-brenier-dynamic-formulation.md)
- [The $c$-transform, $c$-concave functions, and $c$-superdifferentials](c-transform-and-c-concave-functions.md)
- [Kantorovich duality for lower semicontinuous costs](../kantorovich-duality/kantorovich-duality-lsc.md)

## Proof depends on

- [Benamou–Brenier dynamic fluid formulation of $W_2^2$](benamou-brenier-dynamic-formulation.md)
- [Kantorovich duality for lower semicontinuous costs](../kantorovich-duality/kantorovich-duality-lsc.md)
- [The $c$-transform, $c$-concave functions, and $c$-superdifferentials](c-transform-and-c-concave-functions.md)

## Sources

- F. Otto and C. Villani, [*Generalization of an inequality by Talagrand and links with the logarithmic Sobolev inequality*](https://doi.org/10.1006/jfan.1999.3557), J. Funct. Anal. 173(2) (2000), 361–400: Section 3.
- C. Villani, [*Optimal Transport: Old and New*](https://doi.org/10.1007/978-3-540-71050-9), Springer, 2009: Chapter 7 and Chapter 22.
- F. Santambrogio, [*Optimal Transport for Applied Mathematicians*](https://doi.org/10.1007/978-3-319-20828-2), Birkhäuser, 2015: Section 6.1, Theorem 6.1.
