
# Search economy with multi-worker firms

Time is continuous, and risk-neutral agents discount at rate $r \ge 0$. There is a unit measure of workers and a large measure of firms.

- **Firms.** An inactive firm may enter at cost $k$; it then draws a productivity $z > 0$ from a distribution $F$, fixed over its life, and starts with no workers. A firm with productivity $z$ and $n$ workers produces $y(n; z)$, where $y$ is strictly increasing, strictly concave and continuously differentiable in $n$, strictly increasing in $z$, and $y(0; z) = 0$. Posting $v \ge 0$ vacancies costs $c(v)$, strictly increasing, strictly convex and continuously differentiable, with $c'(v) \to 0$ as $v \to 0$ and $c'(v) \to \infty$ as $v \to \infty$.
- **Matching.** A constant-returns matching function $M(u, \bar v)$, decreasing returns in each argument, gives the flow of meetings between the $u$ unemployed workers and the $\bar v$ vacancies. With tightness $\theta = \bar v/u$ and $q(\theta) = M(u, \bar v)/\bar v$, a firm posting $v$ vacancies meets workers at Poisson rate $v q(\theta)$, and an unemployed worker meets firms at rate $\theta q(\theta)$, at random.
- **Separations and income.** An active firm is destroyed at Poisson rate $\delta > 0$, returning its workers to unemployment, and each employed worker separates at rate $s > 0$. Unemployed workers receive $b > 0$, and $\lim_{n \to \infty} y'(n; z) < b$ for every $z$.
- **Values and bargaining.** Let $J(n, t; z)$ be the value of a firm with $n$ workers, $V(n, t; z)$ the value of one of its workers and $V^u(t)$ the value of an unemployed worker; subscripts denote partial derivatives, and $w(n, t; z)$ is the common wage. Wages satisfy the bargaining condition $\varphi J_n = (1 - \varphi)(V - V^u)$ with $\varphi \in (0, 1)$, and the values satisfy

    $$(r + \delta) J - J_t = y(n; z) - n w - s n J_n + \max_{v \ge 0} \bigl\{-c(v) + q(\theta(t))\, v J_n\bigr\},$$

    $$r V - V_t = w + (s + \delta)(V^u - V) + q(\theta(t))\, v(n, t; z)\, V_n - s n V_n,$$

    where $v(n, t; z)$ attains the maximum, and $r V^u - V^u_t = b + \theta(t) q(\theta(t))\, E[V - V^u]$, the expectation being over the firms met, in proportion to their vacancies.

- **Equilibrium.** With $g(n, t; z)$ the density of firms of productivity $z$ over employment and $e(t)$ the entry rate, a *dynamic equilibrium* requires the value equations and bargaining, optimal vacancy posting, free entry $\int J(0, t; z)\, dF(z) \le k$ with equality whenever $e(t) > 0$, the evolution $g_t = -\partial_n\bigl[(q(\theta(t))\, v - s n)\, g\bigr] - \delta g$ for $n > 0$ with entry at $n = 0$ at rate $e(t)$, and consistency of tightness: $\theta(t) = \bar v(t)/u(t)$ with $u(t) = 1 - \int\!\!\int n\, g\, dn\, dF(z)$ and $\bar v(t) = \int\!\!\int v\, g\, dn\, dF(z)$.

*Assumption 1* requires, for every $z$, that

$$n^{-(1 - \varphi)/\varphi} \int_0^n \nu^{(1 - \varphi)/\varphi}\, y'(\nu; z)\, d\nu \to 0$$

as $n \to 0$.

## Expansion

Statement prerequisites:

None: the model is stated directly; it uses no other page of the graph.

Proof prerequisites:

None: this page is a definition and states no result to prove.

## Sources
- D. Acemoglu and W. B. Hawkins, "Search with multi-worker firms", *Theoretical Economics* 9(3):583–628, 2014, <https://doi.org/10.3982/TE1061> (version read: the typeset journal article): Section 2 (the environment, (1)–(3)), Section 3.1 (the value equations (4)–(8), (10)–(15) and Definition 1) and Assumption 1 in Section 3.2.
