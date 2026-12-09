# Two-dimensional parabolic–elliptic Patlak–Keller–Segel system

The two-dimensional parabolic–elliptic Patlak–Keller–Segel (PKS) system couples cell diffusion and chemotactic drift up the gradient of a self-secreted attractant solving Poisson's equation $-\Delta v = u$.

**Definition.** Fix chemotactic sensitivity $\chi > 0$ and nonnegative initial cell density $u_0 \in L^1_+(\mathbb{R}^2)$ with positive total mass $M = \int_{\mathbb{R}^2} u_0(x)\, dx > 0$.

**Whole-plane parabolic–elliptic PKS system.** For cell density $u(x, t) \ge 0$ and chemoattractant potential $v(x, t)$ on $\mathbb{R}^2 \times (0, T)$, with each time slice $u(\cdot, t)$ integrable and of class $C^2$, each $v(\cdot, t)$ of class $C^2$, $t \mapsto u(x, t)$ differentiable, $y \mapsto \ln|x - y|\, u(y, t)$ integrable, and $u(\cdot, t) \to u_0$ in $L^1$ as $t \to 0^+$,

$$\partial_t u = \Delta u - \chi \nabla \cdot (u \nabla v), \qquad -\Delta v = u, \qquad u(\cdot, 0) = u_0,$$

where $v$ is fixed by the two-dimensional Newtonian logarithmic convolution

$$v(x, t) = -\frac{1}{2\pi} \int_{\mathbb{R}^2} \ln|x - y|\, u(y, t)\, dy.$$

## Sources

- E. F. Keller and L. A. Segel, "Initiation of slime mold aggregation viewed as an instability", *Journal of Theoretical Biology* 26(3) (1970), 399–415. <https://doi.org/10.1016/0022-5193(70)90092-5>
- J. Dolbeault and B. Perthame, "Optimal critical mass in the two dimensional Keller–Segel model in $\mathbb{R}^2$", *Comptes Rendus Mathématique* 339(9) (2004), 611–616, Eqs. (1)–(2). <https://doi.org/10.1016/j.crma.2004.08.011>
