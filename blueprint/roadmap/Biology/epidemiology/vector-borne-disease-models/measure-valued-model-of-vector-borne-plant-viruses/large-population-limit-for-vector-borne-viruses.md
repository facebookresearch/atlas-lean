# Large-population limit for vector-borne viruses

This page concerns the measure-valued model of plant viruses carried between host plants by insect vectors, when viruses and vectors are both counted in units of a large parameter $K$. It asks which deterministic system of equations describes the rescaled populations as $K \to \infty$.

**Model.** Host plants sit at the points of a finite set $E$ in a bounded smooth domain $D \subset \mathbb{R}^d$. Insect vectors move in $D$ by reflected Brownian motion, with generator $\Delta$ and normal reflection at $\partial D$. Viruses carry a trait $z$ in a compact set $\mathcal{X} \subset \mathbb{R}^n$. The state is a triple of finite point measures. The first is $\nu_v$ on $E\times\mathcal{X}$ (viruses on plants, one atom $\delta_{(x,z)}$ per virus of trait $z$ on plant $x$). The second is $\nu_u$ on $D$ (vectors not carrying virus). The third is $\nu_c$ on $D \times \mathcal{X}$ (vectors carrying a virus of trait $z$; a vector carries at most one virus). For a measure $\nu$, $\langle \nu, 1\rangle$ denotes its total mass, and $\nu_v^x$ is the restriction of $\nu_v$ to $\{x\}\times\mathcal{X}$, so that $\langle \nu_v^x, 1\rangle$ is the virus load of plant $x$.

A virus of trait $z$ on plant $x$ reproduces at rate $b(x,z)$, its offspring mutating with probability $\mu$ to a trait drawn from a kernel $m(z,\cdot)$. It dies at rate $d(z) + c\,\langle \nu_v^x, 1\rangle$ (logistic competition with the virus load of plant $x$). It is acquired by a free vector at $y$ at rate $\beta(y, x, \langle\nu_v^x,1\rangle, z)$, and a carrying vector at $y$ deposits its virus on plant $x$ at rate $\eta(y,x,z)$. Viruses carried by vectors do not die.

**Scaling.** In the $K$-th model, viruses and vectors each carry weight $1/K$. The rescaled state is $\nu^{(K)} = (\nu_v^{(K)}, \nu_u^{(K)}, \nu_c^{(K)}) = K^{-1}\big(\nu_v(\cdot,K), \nu_u(\cdot,K), \nu_c(\cdot,K)\big)$, where $(\nu_v(\cdot,K), \nu_u(\cdot,K), \nu_c(\cdot,K))$ is the point-measure process of the $K$-th model. Its rates are $c_K = c/K$, $\beta_K = \beta/K$ and $\eta_K = \eta$, and all other parameters do not depend on $K$.

**Assumptions.** Each $m(z,\cdot)$ is a probability density, and the competition parameter satisfies $c > 0$. The rates are bounded: $\sup b < \infty$, $\sup d < \infty$, $\sup_{r\ge 0,\,y,\,z}\sum_{x\in E}\beta(y,x,r,z) < \infty$ and $\sup_{y,z}\sum_{x\in E}\eta(y,x,z) < \infty$. Beyond that, $\beta$ is Lipschitz continuous in all its arguments, and $\eta$ is continuous. Two conditions apply to the initial masses. First, their third moments are bounded uniformly in $K$: $\sup_K\mathbb{E}\big[\langle\nu^{(K)}_\alpha(0),1\rangle^3\big]<\infty$ for $\alpha\in\{v,u,c\}$. Second, they converge in law, for the weak topology, to deterministic limits $\xi_v(0)$, $\xi_u(0)$, $\xi_c(0)$. These limits are absolutely continuous with respect to counting measure on $E$ times Lebesgue measure on $\mathcal{X}$, Lebesgue measure on $D$, and Lebesgue measure on $D\times\mathcal{X}$, respectively. Their densities are the initial data $g_v(0,x,z)$, $g_u(0,y)$ and $g_c(0,y,z)$ of the system below.

**Notation.** In the equations below, $g_v = g_v(t,x,z)$, $g_u = g_u(t,y)$ and $g_c = g_c(t,y,z)$. The expression $g_v(z')$ abbreviates $g_v(t,x,z')$, and $\int g_v$ abbreviates the virus load $\int_{\mathcal{X}} g_v(t,x,z')\,dz'$ of plant $x$. Both $\Delta$ and $\Delta_y$ denote the Laplacian in $y \in D$. The Neumann boundary conditions are $\nabla_y g_u\cdot\vec n = 0$ and $\nabla_y g_c\cdot\vec n = 0$ on $\partial D$, where $\vec n$ is the normal to $\partial D$.

**Theorem.** Under the assumptions above, as $K \to \infty$, $\nu^{(K)} \to \xi$ in law, where $\xi$ has densities $(g_v, g_u, g_c)$ forming the unique solution of

$$\partial_t g_v = (1-\mu)b\,g_v + \mu\!\int_{\mathcal{X}}\! b(x,z')m(z',z)g_v(z')\,dz' - \Big[d(z) + c\!\int_{\mathcal{X}}\! g_v\,dz'\Big]g_v - \Big[\int_D \beta\big(y,x,\textstyle\int g_v,z\big) g_u(y)\,dy\Big] g_v + \int_D \eta(y,x,z)\,g_c(y,z)\,dy,$$

$$\partial_t g_u = \Delta g_u - \Big[\sum_{x\in E}\int_{\mathcal{X}} \beta\big(y,x,\textstyle\int g_v,z\big)g_v(x,z)\,dz\Big]g_u + \sum_{x\in E}\int_{\mathcal{X}} \eta(y,x,z)\,g_c(y,z)\,dz,$$

$$\partial_t g_c = \Delta_y g_c + \Big[\sum_{x\in E}\beta\big(y,x,\textstyle\int g_v,z\big)g_v(x,z)\Big]g_u - \Big[\sum_{x\in E}\eta(y,x,z)\Big]g_c,$$

with Neumann boundary conditions on $\partial D$ and the initial data above.

## Expansion

The limit follows from three ingredients: martingale problems for the rescaled measure-valued process, tightness via moment bounds on the total mass, and uniqueness for the limiting system.

## Sources

- Mario Ayala, Jerome Coville and Raphael Forien, "A measure-valued stochastic model for vector-borne viruses", Latin American Journal of Probability and Mathematical Statistics 21 (2024), 1145, <https://doi.org/10.30757/alea.v21-45>; numbering as in arXiv:2211.04563: Theorem 1.5 (Section 1); Theorems 3.1 and 3.2 (Section 3).
