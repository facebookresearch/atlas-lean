# Linear instability of the virus-free state

This page concerns the deterministic large-population limit of the vector-borne plant-virus model in which viruses carried by vectors do not die. It asks when a virus trait introduced at low density on one plant grows, in the linearization around the state with no virus and free vectors spread uniformly.

**Setting.** Host plants sit at the points of a finite set $E$ in a bounded smooth domain $D \subset \mathbb{R}^d$, and viruses carry a trait $z$ in a compact set $\mathcal{X}$. A virus of trait $z$ on plant $x$ reproduces at rate $b(x,z)$, its offspring mutating with probability $\mu \in [0,1]$ to a trait drawn from a probability density $m(z,\cdot) \ge 0$. It dies at rate $d(z)$ plus $c > 0$ times the virus load of its plant. It is acquired by a free vector at $y$ at rate $\beta(y,x,r,z)$, where $r$ is the virus load of plant $x$, and a carrying vector at $y$ deposits it on plant $x$ at rate $\eta(y,x,z)$. The rates $b$, $d$, $\beta$ and $\eta$ are nonnegative and bounded.

The densities $g_v(t,x,z)$ (viruses on plants), $g_u(t,y)$ (free vectors) and $g_c(t,y,z)$ (vectors carrying a virus of trait $z$) solve the limit system

$$\partial_t g_v = (1-\mu)b\,g_v + \mu\!\int_{\mathcal{X}}\! b(x,z')m(z',z)g_v(z')\,dz' - \Big[d(z) + c\!\int_{\mathcal{X}}\! g_v\,dz'\Big]g_v - \Big[\int_D \beta\big(y,x,\textstyle\int g_v,z\big) g_u(y)\,dy\Big] g_v + \int_D \eta(y,x,z)\,g_c(y,z)\,dy,$$

$$\partial_t g_u = \Delta g_u - \Big[\sum_{x\in E}\int_{\mathcal{X}} \beta\big(y,x,\textstyle\int g_v,z\big)g_v(x,z)\,dz\Big]g_u + \sum_{x\in E}\int_{\mathcal{X}} \eta(y,x,z)\,g_c(y,z)\,dz,$$

$$\partial_t g_c = \Delta_y g_c + \Big[\sum_{x\in E}\beta\big(y,x,\textstyle\int g_v,z\big)g_v(x,z)\Big]g_u - \Big[\sum_{x\in E}\eta(y,x,z)\Big]g_c,$$

with Neumann boundary conditions on $\partial D$. Here $g_v(z') = g_v(t,x,z')$, $\int g_v = \int_{\mathcal{X}} g_v(t,x,z')\,dz'$ is the virus load of plant $x$, and $\Delta$ and $\Delta_y$ denote the Laplacian in $y \in D$.

**Virus-free equilibrium and linearization.** The virus-free equilibrium is $(g_v, g_u, g_c) = (0, 1, 0)$, with the vector density normalized to $1$ on $D$. Set

$$R(x,z) = (1-\mu)b(x,z) - d(z) - \int_D \beta(y,x,0,z)\,dy.$$

The linearization of the system at this equilibrium governs a perturbation $(h_v(t,x,z), h_u(t,y), h_c(t,y,z))$, with each component bounded and measurable in its space variables, through

$$\partial_t h_v = R(x,z)\,h_v + \mu\!\int_{\mathcal{X}}\! b(x,z')m(z',z)h_v(t,x,z')\,dz' + \int_D \eta(y,x,z)\,h_c(t,y,z)\,dy,$$

$$\partial_t h_u = \Delta h_u - \sum_{x\in E}\int_{\mathcal{X}}\beta(y,x,0,z)\,h_v(t,x,z)\,dz + \sum_{x\in E}\int_{\mathcal{X}}\eta(y,x,z)\,h_c(t,y,z)\,dz,$$

$$\partial_t h_c = \Delta_y h_c + \sum_{x\in E}\beta(y,x,0,z)\,h_v(t,x,z) - \Big[\sum_{x\in E}\eta(y,x,z)\Big]h_c,$$

with Neumann boundary conditions on $\partial D$. The equations for $h_u$ and $h_c$ are understood in mild form, through the Neumann heat semigroup on $D$. The equation for $h_v$ holds for every $(x,z)$ as an ordinary differential equation in $t$. The pair $(h_v, h_c)$ solves a closed system that does not involve $h_u$.

**Proposition.** In the linearization of the system at the virus-free equilibrium $(0,1,0)$, take a perturbation with $h_c(0) = 0$ and $h_v(0) \ge 0$ on $E \times \mathcal{X}$, and a point $(x,z)$ with $h_v(0,x,z) > 0$. If $R(x,z) > 0$, then $h_v(t,x,z) \ge h_v(0,x,z)e^{R(x,z)t}$ increases in $t$: trait $z$ invades plant $x$ at the linear level.

## Expansion

The persistence criterion compares two rates. The first is the per-capita growth of trait $z$ at low density, $(1-\mu)b - d$. The second is the loss rate to vectors at unit vector density and zero virus load, $\int_D\beta(y,x,0,z)\,dy$. This is a linearized invasion criterion at the virus-free equilibrium $(0,1,0)$, not a bound valid for every vector density.

The bound holds because the subsystem for $(h_v, h_c)$ is cooperative. Its coupling coefficients $\mu\, b\, m$, $\eta$ and $\beta(\cdot,\cdot,0,\cdot)$ are nonnegative, and the Neumann heat semigroup preserves positivity, so $h_v \ge 0$ and $h_c \ge 0$ for all $t \ge 0$. Dropping the nonnegative mutation and deposition terms gives $\partial_t h_v(t,x,z) \ge R(x,z)\,h_v(t,x,z)$. Hence $h_v(t,x,z) \ge h_v(0,x,z)e^{R(x,z)t} > 0$ and $\partial_t h_v(t,x,z) > 0$.

The source states this as $\liminf_{t\to\infty} g_v(t,x,z) > 0$ for the nonlinear system, with $\beta(y,x,z)$ undefined, but its proof treats only this linearization. The nonlinear claim fails when the conserved vector density differs from $1$.

## Sources

- Mario Ayala, Jerome Coville and Raphael Forien, "A measure-valued stochastic model for vector-borne viruses", Latin American Journal of Probability and Mathematical Statistics 21 (2024), 1145, <https://doi.org/10.30757/alea.v21-45>; numbering as in arXiv:2211.04563: Proposition 1.7 (Section 1).
