# Spatial competitive exclusion under fear

This page asks what happens in the long run to two diffusing competitors on a bounded domain. The fearful competitor $v$ has a fear level $k(x)$ that varies in space, and the parameters lie in the classical competitive-exclusion regime.

**Model.** Two competitor densities $u(x,t), v(x,t) \ge 0$ at position $x$ in a bounded domain $\Omega \subset \mathbb{R}^n$ and time $t \ge 0$, where $v$ is "fearful" of $u$. A fear function $k(x) \ge 0$ divides the birth term of $v$ by $1 + k(x)u$,

$$u_t = d_1 \Delta u + a_1 u - b_1 u^2 - c_1 uv, \qquad v_t = d_2 \Delta v + \frac{a_2 v}{1 + k(x) u} - b_2 v^2 - c_2 uv.$$

Here $\Delta$ is the Laplacian in $x$, $d_1, d_2 > 0$ are the diffusion rates, and $a_i$, $b_i$ and $c_i$ ($i = 1, 2$) are positive intrinsic growth rates, intraspecific competition rates and interspecific competition rates. The Neumann boundary conditions are $\partial u/\partial \nu = \partial v/\partial \nu = 0$ on $\partial \Omega$, where $\nu$ is the outward unit normal. Flat positive initial data means $u(x,0) \equiv c$ and $v(x,0) \equiv d$ for constants $c, d > 0$. A null set is a set of Lebesgue measure zero.

**Theorem.** On a bounded domain $\Omega \subset \mathbb{R}^n$ with Neumann boundary conditions, diffusion rates $d_1, d_2 > 0$, flat positive initial data and a spatially varying fear function $k(x) \in C^1(\Omega)$ with $k \ge 0$ vanishing only on a null set, if $a_1/a_2 > \max\{b_1/c_2, c_1/b_2\}$, then the solution $(u, v)$ converges uniformly to $(a_1/b_1, 0)$ as $t \to \infty$.

## Expansion

Fear only lowers the per-capita growth of $v$, so $(u, v)$ is bounded by comparison with the classical fear-free Lotka–Volterra system: $v \le \bar v$ where $(\bar u, \bar v)$ solves the system with $k \equiv 0$. Under the classical exclusion condition $\bar v \to 0$, and nonnegativity squeezes $v \to 0$; the $u$-equation then reduces to logistic growth with limit $a_1/b_1$. Fear can therefore never rescue the weaker competitor.

## Sources

- Vaibhava Srivastava, Eric M. Takyi and Rana D. Parshad, "The effect of "fear" on two species competition", Mathematical Biosciences and Engineering 20 (2023), 8814–8855, <https://doi.org/10.3934/mbe.2023388>; numbering as in arXiv:2210.10280: Theorem 3.9.
