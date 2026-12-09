# Characterization of $AC^2$ curves in Wasserstein space

A curve $(\mu_t)_{t \in [0, 1]}$ in $(\mathcal{P}_2(\mathbb{R}^d), W_2)$ is $2$-absolutely continuous if and only if it solves the continuity equation with a velocity field $v_t \in L^2(\mu_t)$ whose $L^2(\mu_t)$ norm equals the metric derivative $|\mu'|(t)$ almost everywhere.

**Theorem (Ambrosio–Gigli–Savaré, Theorem 8.3.1).** Let $(\mu_t)_{t \in [0, 1]}$ be a curve in the metric space $(\mathcal{P}_2(\mathbb{R}^d), W_2)$.

1. **From $AC^2$ to continuity equation:** If $(\mu_t) \in AC^2([0, 1]; (\mathcal{P}_2(\mathbb{R}^d), W_2))$, meaning there exists $m \in L^2(0, 1)$ with $W_2(\mu_s, \mu_t) \le \int_s^t m(r)\, dr$ for all $0 \le s \le t \le 1$, then there exists a Borel vector field $v : [0, 1] \times \mathbb{R}^d \to \mathbb{R}^d$ solving $\partial_t \mu_t + \nabla \cdot (v_t \mu_t) = 0$ distributionally such that $\|v_t\|_{L^2(\mu_t)} \le |\mu'|(t)$ for a.e. $t \in (0, 1)$, where $|\mu'|(t) := \lim_{h \to 0} W_2(\mu_{t+h}, \mu_t) / |h|$.
2. **From continuity equation to $AC^2$:** Conversely, if $(\mu_t)$ is narrowly continuous, satisfies $\partial_t \mu_t + \nabla \cdot (v_t \mu_t) = 0$ with $\int_0^1 \|v_t\|_{L^2(\mu_t)}^2\, dt < \infty$, and $\mu_0 \in \mathcal{P}_2(\mathbb{R}^d)$, then $(\mu_t) \in AC^2([0, 1]; (\mathcal{P}_2(\mathbb{R}^d), W_2))$ and $|\mu'|(t) \le \|v_t\|_{L^2(\mu_t)}$ for a.e. $t \in (0, 1)$.
3. **Unique minimal-norm tangent velocity:** The minimal-norm velocity field $v_t$ satisfying $\|v_t\|_{L^2(\mu_t)} = |\mu'|(t)$ a.e. is uniquely determined for a.e. $t$ as the unique solution lying in the gradient closure $\overline{\{\nabla \varphi : \varphi \in C_c^\infty(\mathbb{R}^d)\}}^{L^2(\mu_t)}$.

**Proof sketch.** For (2), applying the Benamou–Brenier action bound on every subinterval $[s, t] \subseteq [0, 1]$ gives $W_2^2(\mu_s, \mu_t) \le (t - s) \int_s^t \|v_r\|_{L^2(\mu_r)}^2\, dr$, establishing $AC^2$ and $|\mu'|(t) \le \|v_t\|_{L^2(\mu_t)}$ a.e. For (1), testing $\varphi \in C_c^\infty((0, 1) \times \mathbb{R}^d)$ against difference quotients $\frac{1}{h}(\mu_{t+h} - \mu_t)$ via optimal plans bounds $|\iint \partial_t \varphi\, d\mu_t\, dt| \le \bigl(\int |\mu'|^2 dt\bigr)^{1/2} \|\nabla\varphi\|_{L^2(dt \otimes \mu_t)}$; the Riesz representation theorem on $\overline{\{\nabla\varphi : \varphi \in C_c^\infty\}}^{L^2(dt \otimes \mu_t)}$ produces the unique gradient-closure velocity $v$ satisfying (1) and (3).

## Depends on

- [Wasserstein distance](../wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Weak solutions of the continuity equation in probability spaces](continuity-equation-weak-solutions.md)

## Proof depends on

- [Benamou–Brenier dynamic fluid formulation of $W_2^2$](benamou-brenier-dynamic-formulation.md)
- [Ambrosio's superposition principle for the continuity equation](superposition-principle-continuity-equation.md)

## Sources

- L. Ambrosio, N. Gigli, and G. Savaré, [*Gradient Flows in Metric Spaces and in the Space of Probability Measures*](https://doi.org/10.1007/978-3-7643-8722-8), 2nd ed., Birkhäuser, 2008: Chapter 8, Theorem 8.3.1 and Proposition 8.4.5.
- F. Santambrogio, [*Optimal Transport for Applied Mathematicians*](https://doi.org/10.1007/978-3-319-20828-2), Birkhäuser, 2015: Section 5.3.2, Theorem 5.14.
