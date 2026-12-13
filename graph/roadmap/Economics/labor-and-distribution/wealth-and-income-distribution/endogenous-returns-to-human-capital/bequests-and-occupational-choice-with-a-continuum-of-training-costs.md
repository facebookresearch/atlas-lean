
# Bequests and occupational choice with a continuum of training costs

- **Occupations.** A compact space $\mathcal H$ of occupations is used, with physical capital $k$, to produce a single final good, whose price is $1$. Occupation $h$ has an exogenous training cost $x(h) \ge 0$ in units of output. The set of training costs is an interval $[0, X]$ (condition [R]).
- **Production.** Output is $f(k, \lambda)$, where $\lambda$ is the distribution of the population over occupations; $f$ is continuous, strictly quasiconcave and homogeneous of degree one. If, for some set $D \subseteq [0, X]$ of positive Lebesgue measure, no one occupies an occupation with training cost in $D$, then no output can be produced (condition [E]).
- **Prices.** The rate of interest $r > -1$ is exogenous and constant. For a wage function $w = (w(h))_{h \in \mathcal H}$, let $c(w, r)$ be the unit cost of output; $w$ is a *supporting price* if $c(w, r) = 1$.
- **Families.** A continuum of identical families $i \in [0, 1]$ has one member in each generation. A member with consumption $c$, whose child has wealth $y'$ and value $V$, has utility

    $$U(c) + \delta\bigl[\theta V + (1 - \theta) W(y')\bigr], \qquad \delta \in (0, 1), \quad \theta \in [0, 1],$$

    where $U$ and $W$ are smooth, increasing and strictly concave, and $U'(c) \to \infty$ as $c \to 0$.

- **Bequests.** A member of generation $t$ with financial bequest $b$ and occupation $h$ has wealth $y = (1 + r) b + w_t(h)$, and chooses a financial bequest $b' \ge 0$ and an occupation $h'$ for her child to maximize $U(y - x(h') - b') + \delta[\theta V_{t+1}(y') + (1 - \theta) W(y')]$, where $y' = (1 + r) b' + w_{t+1}(h')$.
- **Equilibrium.** A *competitive equilibrium* is a sequence of wage functions $w_t$, bequests and occupations of every family, value functions $V_t$ and occupational distributions $\lambda_t$ such that each member chooses optimally, the choices aggregate to $\lambda_t$, $w_t$ is a supporting price at which $(\lambda_t, k_t)$ maximizes profit for some $k_t$, and $V_t(y)$ is the maximized value at wealth $y$. A *steady state* is a competitive equilibrium in which $(w_t, \lambda_t, V_t)$ does not depend on $t$, output and all wages are positive, and every family's wealth is finite; its wage function is a *steady-state wage function*. An occupation is *chosen* if some family chooses it. A wage function $w$ is an *equivalent representation* of a steady-state wage function $\hat w$ if $w = \hat w$ on chosen occupations and the steady state with $\hat w$ replaced by $w$ is again a steady state.
- **Benchmark.** For $w > 0$ and $r > -1$, consider a parent with wealth $y$ who chooses $b \in [0, y]$ to maximize $U(y - b) + \delta[\theta V(y') + (1 - \theta) W(y')]$ with $y' = w + (1 + r) b$, where $V$ is the value function of this problem, and let $y' = \varphi(y; w, r)$ be the optimal choice. Condition [UN] requires that, for every $w > 0$ and $r > -1$, the iterates of $\varphi(\cdot; w, r)$ from every $y > 0$ converge in $[w, \infty]$ to one and the same limit, the *limit wealth* $\Omega(w, r)$.
- **Returns.** For a wage function on training costs with *baseline wage* $w = w(0)$, the *average return* to occupational investment $x > 0$ is $\rho(x) = (w(x) - w)/x$. As in the source, $w$ denotes both the wage function and the baseline wage $w(0)$; the argument distinguishes them.

## Depends on

None: the model is stated directly; it uses no other page of the graph.

## Proof depends on

None: this page is a definition and states no result to prove.

## Sources
- D. Mookherjee and D. Ray, "Inequality and markets: some implications of occupational diversity", *American Economic Journal: Microeconomics* 2(4):38–76, 2010, <https://doi.org/10.1257/mic.2.4.38> (version read: the typeset journal article): Section I (occupations and training, conditions [R] and [E], production, prices, families (1), bequests (2) and equilibrium), Section II.A–B (the benchmark exercise (3), long-run wealth and condition [UN]), Section III (the continuous equivalent representation) and the definition of the average return before Proposition 2.
