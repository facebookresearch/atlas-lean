# Ultra-singular self-similar solution of diffusion with nonlinear absorption

**Setting.** A morphogen produced at the boundary $x = 0$ of a one-dimensional tissue, diffusing and undergoing nonlinear self-enhanced degradation of order $p > 1$, is modeled by $u_t = u_{xx} - u^p$ on $x > 0$. In the limit of an infinitely strong source with zero initial data,

$$u_t = u_{xx} - u^p \ \ (x,t) \in (0,\infty)^2, \qquad u(0,t) = \infty, \qquad u(x,0) = 0,$$

which has the singular stationary solution

$$v_\infty(x) = \Big(\frac{2(p+1)}{(p-1)^2}\Big)^{\frac{1}{p-1}} x^{-\frac{2}{p-1}}.$$

Seek solutions of the form $u(x,t) = v_\infty(x)\,\phi(\zeta)$ with $\zeta = \ln(x/\sqrt t)$. The self-similar profile $\phi$ must solve

$$\phi'' + \Big(\frac{e^{2\zeta}}{2} - \frac{p+3}{p-1}\Big)\phi' + \frac{2(p+1)}{(p-1)^2}\,\phi\,(1 - \phi^{p-1}) = 0 \qquad (\zeta \in \mathbb{R}),$$

$$\phi(\zeta) \to 1,\ \phi'(\zeta) \to 0 \ \text{ as } \zeta \to -\infty; \qquad \phi(\zeta) \to 0,\ \phi'(\zeta) \to 0 \ \text{ as } \zeta \to +\infty.$$

**Theorem.** For every $p > 1$ there is a unique weak solution $\phi$ of the profile equation in the admissible class

$$\mathcal{A} = \{\phi \in H^1_{\mathrm{loc}}(\mathbb{R}) : \phi - \eta \in H^1(\mathbb{R}, d\mu),\ 0 \le \phi \le 1\},$$

for every smooth $\eta$ with $\eta = 1$ on $(-\infty, 0]$ and $\eta = 0$ on $[1, \infty)$, where $H^1(\mathbb{R}, d\mu)$ is the weighted Sobolev space with

$$d\mu(\zeta) = \rho(\zeta)\,d\zeta, \qquad \rho(\zeta) = \exp\Big\{\frac{e^{2\zeta}}{4} - \frac{p+3}{p-1}\,\zeta\Big\}.$$

 Moreover $\phi \in C^\infty(\mathbb{R})$ solves the equation classically, $0 < \phi < 1$, $\phi$ is strictly decreasing, and $\phi$ satisfies both limit conditions.

The corresponding $u = v_\infty(x)\phi(\ln(x/\sqrt t))$ is an ultra-singular self-similar solution: infinite at $x = 0$ for all $t > 0$, yet vanishing at $t = 0$ for every $x > 0$.

## Expansion

Multiplying by $\rho$ turns the equation into $(\rho\phi')' + \frac{2(p+1)}{(p-1)^2}\rho\,\phi(1 - \phi^{p-1}) = 0$, since $\rho'/\rho$ is exactly the drift coefficient, so solutions are critical points of a weighted energy. Existence follows by minimization over the class $\mathcal{A}$, where weighted Poincaré inequalities on half-lines $[R,\infty)$ and $(-\infty, R]$ give coercivity; uniqueness uses a convexity property of the energy along suitable interpolating paths between two solutions in $\mathcal{A}$. The rapidly growing drift $e^{2\zeta}/2$ forces superexponential decay of $\phi$ at $+\infty$, while at $-\infty$ the profile approaches the stable state $\phi = 1$ of the reaction term $\phi(1 - \phi^{p-1})$.

Derived here, not stated in the source, and found numerically: without $0 \le \phi \le 1$ the solution is not unique. For $p = 2$ the profile equation reads $\phi'' + (e^{2\zeta}/2 - 5)\phi' + 6\phi(1 - \phi) = 0$. As $\zeta \to -\infty$ its linearization at $1$ is $\psi'' - 5\psi' - 6\psi = 0$, with modes $e^{6\zeta}$ and $e^{-\zeta}$, so a solution tending to $1$ with $\phi - \eta$ in the weighted space has $\phi \approx 1 + s\,e^{6\zeta}$. Shooting from $\zeta = -25$ along this mode with the classical fourth-order Runge–Kutta scheme, and choosing $s$ so that $\phi \to 0$ as $\zeta \to +\infty$, gives two solutions: $s \approx -0.0022084$, with $0 < \phi < 1$, and $s \approx -0.0341295$, with a minimum $\phi \approx -2.0545$ at $\zeta \approx 1.150$. These digits do not change when the steps ($10^{-3}$ for $\zeta < 0$ and $2.5 \cdot 10^{-4}$ for $\zeta \ge 0$, integrating up to $\zeta = 3.5$) are halved twice and the interval is extended to $\zeta = 4$. The second solution has $1 - \phi \approx 0.0341\, e^{6\zeta}$ as $\zeta \to -\infty$, and $\phi \approx c\,e^{3\zeta}e^{-e^{2\zeta}/4}$ with $c \approx -1.106$ as $\zeta \to +\infty$ ($e^{3\zeta}e^{-e^{2\zeta}/4}$ solves the linearization at $0$ exactly; the ratio is $-1.106$ for $1.8 \le \zeta \le 2.4$, beyond which the computed values are limited by the precision of $s$). So $\rho\,(\phi - \eta)^2$ and $\rho\,(\phi - \eta)'^2$ are integrable at both ends, and $\phi$ satisfies both limit conditions. For non-integer $p$, $\phi^{p-1}$ is not real when $\phi < 0$, so there the profile equation itself presupposes $\phi \ge 0$.

## Remarks

Gordon and Muratov state the result as their Theorem 1: "There exists a unique weak solution $\phi$ of (8), such that $\phi-\eta\in H^{1}(\mathbb{R},d\mu)$, with $\mu$ defined in (12), for every $\eta\in C^{\infty}(\mathbb{R})$, such that $\eta(\zeta)=1$ for all $\zeta\leq 0$ and $\eta(\zeta)=0$ for all $\zeta\geq 1$. Furthermore, $\phi\in C^{\infty}(\mathbb{R})$, satisfies (8) classically and $0<\phi<1$. In addition, $\phi$ is strictly decreasing and satisfies (9) and (10)." Without $0 \le \phi \le 1$ its uniqueness clause fails, see the Expansion. The bound is presupposed throughout their Section 2, which announces "Here we establish their existence and uniqueness for all $p>1$ within a natural class of functions": the similarity ansatz (7) is taken "for some function $0\leq\phi(\zeta)\leq 1$, which will be referred to as the self-similar profile"; the proof of Theorem 1 works in "the natural admissible class $\mathcal{A}$ defined as: $\mathcal{A}:=\{\phi\in H^{1}_{\mathrm{loc}}(\mathbb{R}):\phi-\eta\in H^{1}(\mathbb{R},d\mu),\ 0\leq\phi\leq 1\}$" (22); and its Step 5 proves uniqueness supposing "that there are two functions $\phi_{1},\phi_{2}\in\mathcal{A}$ which solve (8)".

## Sources

- P. V. Gordon and C. B. Muratov, "Self-similarity and long-time behavior of solutions of the diffusion equation with nonlinear absorption and a boundary source", Networks and Heterogeneous Media 7 (2012), no. 4, 767–780, <https://doi.org/10.3934/nhm.2012.7.767>. The refereed version of the preprint cited next. Locators and quotations are those of arXiv:1201.2243v1.
- P. V. Gordon and C. B. Muratov, "Self-similarity and long-time behavior of solutions of the diffusion equation with nonlinear absorption and a boundary source", arXiv:1201.2243v1 (2012), Section 2 (similarity ansatz (7), profile equation (8), Theorem 1, Lemma 1, the admissible class (22) and Step 5 of the proof of Theorem 1), <https://arxiv.org/abs/1201.2243v1>.
