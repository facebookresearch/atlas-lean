# Ambrosio's superposition principle for the continuity equation

Every narrowly continuous weak solution $(\mu_t)_{t \in [0, 1]}$ of the continuity equation with square-integrable velocity field $v_t$ can be lifted to a probability measure $\eta$ on absolutely continuous paths in $\mathbb{R}^d$ solving the characteristic ODE $\dot\gamma(t) = v_t(\gamma(t))$.

**Theorem (Ambrosio, 2008; Ambrosio–Gigli–Savaré, Theorem 8.2.1).** Let $(\mu_t)_{t \in [0, 1]} \subset \mathcal{P}(\mathbb{R}^d)$ be a narrowly continuous curve and let $v : [0, 1] \times \mathbb{R}^d \to \mathbb{R}^d$ be a Borel vector field solving the [continuity equation](continuity-equation-weak-solutions.md) $\partial_t \mu_t + \nabla \cdot (v_t \mu_t) = 0$ in the sense of distributions and satisfying the kinetic integrability bound

$$
\int_0^1 \int_{\mathbb{R}^d} |v_t(x)|^p\, d\mu_t(x)\, dt < \infty \qquad \text{for some } p > 1
$$

(or $\int_0^1 \int_{\mathbb{R}^d} \frac{|v_t(x)|}{1 + |x|}\, d\mu_t(x)\, dt < \infty$ for $p = 1$). Then there exists a Borel probability measure $\eta \in \mathcal{P}(C([0, 1]; \mathbb{R}^d))$ concentrated on absolutely continuous curves $\gamma \in AC([0, 1]; \mathbb{R}^d)$ such that:

1. **Marginal evaluation:** $(e_t)_\# \eta = \mu_t$ for every $t \in [0, 1]$, where $e_t(\gamma) := \gamma(t)$;
2. **Characteristic ODE:** for $\eta$-a.e. $\gamma$, $\dot{\gamma}(t) = v_t(\gamma(t))$ for Lebesgue-a.e. $t \in [0, 1]$;
3. **Action equality:** $\int_{C([0, 1]; \mathbb{R}^d)} \int_0^1 |\dot\gamma(t)|^p\, dt\, d\eta(\gamma) = \int_0^1 \int_{\mathbb{R}^d} |v_t(x)|^p\, d\mu_t(x)\, dt$.

## Expansion

Break this frontier lifting theorem into four sub-results: (1) spatial Gaussian mollification of $(\mu_t, v_t \mu_t)$ to smooth pairs $(\mu_t^\varepsilon, v_t^\varepsilon \mu_t^\varepsilon)$ with non-increasing convex kinetic energy $\int |v_t^\varepsilon|^p d\mu_t^\varepsilon \le \int |v_t|^p d\mu_t$; (2) classical Cauchy–Lipschitz flow maps $X_t^\varepsilon$ of the mollified vector fields lifting $\mu_t^\varepsilon$ to path measures $\eta^\varepsilon$; (3) Prokhorov tightness of $\{\eta^\varepsilon\}$ in $\mathcal{P}(C([0, 1]; \mathbb{R}^d))$ via uniform $W^{1,p}$ path energy bounds; and (4) passage to a narrow limit $\eta$ verifying $(e_t)_\# \eta = \mu_t$ and $\dot\gamma(t) = v_t(\gamma(t))$ $\eta$-a.e.

## Depends on

- [Weak solutions of the continuity equation in probability spaces](continuity-equation-weak-solutions.md)

## Proof depends on

- [Weak solutions of the continuity equation in probability spaces](continuity-equation-weak-solutions.md)

## Sources

- L. Ambrosio, N. Gigli, and G. Savaré, [*Gradient Flows in Metric Spaces and in the Space of Probability Measures*](https://doi.org/10.1007/978-3-7643-8722-8), 2nd ed., Birkhäuser, 2008: Chapter 8, Theorem 8.2.1.
- L. Ambrosio, [*Transport equation and Cauchy problem for non-smooth vector fields*](https://doi.org/10.1007/978-3-540-75914-0_1), in *Calculus of Variations and Nonlinear Partial Differential Equations*, Lecture Notes in Mathematics 1927, Springer, 2008, 1–41: Section 3.
