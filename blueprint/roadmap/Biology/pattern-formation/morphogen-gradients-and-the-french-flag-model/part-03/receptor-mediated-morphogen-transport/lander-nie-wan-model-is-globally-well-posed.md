# Lander–Nie–Wan model is globally well-posed

This page is about the evolution problem of the Lander–Nie–Wan model of morphogen transport with reversible receptor binding. It asks whether, for biologically admissible initial data, the time-dependent system has a unique solution for all times, how regular it is, and whether it keeps the concentrations in their biological range.

**Model.** Let $\Omega \subset \mathbb{R}^n$ be a bounded domain with $C^{1,1}$ boundary split into two disjoint parts, $\partial\Omega = \Gamma_D \sqcup \Gamma_N$, and let $p > n \ge 1$. Free morphogen $l(t,x)$ diffuses in the tissue, binds receptors whose total (free plus bound) concentration is normalized to $1$, unbinds, and is degraded only in the bound state $s(t,x)$. After nondimensionalization the Lander–Nie–Wan model reads

$$
\begin{aligned}
\partial_t l - D\Delta l &= \delta s - l(1-s), && (t,x) \in (0,\infty)\times\Omega,\\
\partial_t s &= -(\delta+\epsilon)s + l(1-s), && (t,x) \in (0,\infty)\times\Omega,\\
-D\,\nabla_n l &= -\nu \ \text{ on } \Gamma_N, \qquad l = 0 \ \text{ on } \Gamma_D,
\end{aligned}
$$

with diffusion $D > 0$, unbinding rate $\delta > 0$, degradation rate $\epsilon > 0$ and a time-independent source flux $0 \le \nu \in W^{1-1/p}_p(\Gamma_N)$ entering through $\Gamma_N$. Initial data satisfy $l_0, s_0 \in W^1_p(\Omega)$, $0 \le l_0$, $0 \le s_0 < 1$, and $l_0 = s_0 = 0$ on $\Gamma_D$, and the solution starts from them: $l(0) = l_0$, $s(0) = s_0$. A global solution is a pair $(l,s)$ that satisfies the system and these initial conditions for all $t \in [0,\infty)$.

Here $\nabla_n$ is the derivative in the direction of the outer normal vector to $\Gamma_N$. $W^k_p = W^k_p(\Omega)$ is the Sobolev space of functions on $\Omega$ whose derivatives up to order $k$ lie in $L^p(\Omega)$, and $W^{1-1/p}_p(\Gamma_N)$ is the space of boundary traces on $\Gamma_N$ of functions in $W^1_p(\Omega)$. For an interval $I$ and a Banach space $X$, $C(I;X)$ is the space of continuous maps from $I$ to $X$, and $C^1(I;X)$ is the space of continuously differentiable ones. $l_\infty$ is the free-morphogen component of the nonnegative steady state of the system, given in [Lander–Nie–Wan model has a unique steady state](lander-nie-wan-model-has-a-unique-steady-state.md): the function $0 \le l_\infty \in W^2_p(\Omega)$ with $-D\Delta l_\infty = -\epsilon\, l_\infty/(\delta+\epsilon+l_\infty)$ in $\Omega$, $-D\nabla_n l_\infty = -\nu$ on $\Gamma_N$ and $l_\infty = 0$ on $\Gamma_D$.

**Theorem.** There is a unique global solution with $l - l_\infty \in C([0,\infty); W^1_p) \cap C^1((0,\infty); W^1_p) \cap C((0,\infty); W^3_p)$ and $s \in C^1([0,\infty); W^1_p)$, and it respects the biological bounds

$$
0 \le l(t,x), \qquad 0 \le s(t,x) < 1 \qquad \text{for all } (t,x) \in [0,\infty)\times\Omega.
$$

## Expansion

For the evolution, write $z = (l - l_\infty, s)$; the diffusion operator generates an analytic semigroup on $W^1_p$ with homogeneous mixed boundary conditions, and the reaction terms are locally Lipschitz, so a unique maximal mild solution exists and satisfies a Duhamel formula, with blow-up of the $W^1_p$ norm the only obstruction to globality. Invariance of $\{l \ge 0,\ 0 \le s < 1\}$ follows from the sign structure of the reaction terms, and a priori bounds from the semigroup estimates and a singular Gronwall inequality exclude finite-time blow-up.

## Sources

- M. Małogrosz, *Well-posedness and asymptotic behavior of a multidimensional model of morphogen transport*, arXiv:1112.5833 (2011), Section 3, Theorem 2. <https://doi.org/10.48550/arXiv.1112.5833>
- A. D. Lander, Q. Nie and F. Y. M. Wan, *Do morphogen gradients arise by diffusion?*, Developmental Cell 2 (2002) 785–796 (origin of the model).
