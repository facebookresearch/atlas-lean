# Competitive equilibrium with occupational choice

This page sets up an economy in which families leave financial bequests and choose costly occupations for their children from a continuum of training costs, and defines what a competitive equilibrium of that economy is.

- **Occupations.** A compact space $\mathcal H$ of occupations is used, with physical capital $k$, to produce a single final good, whose price is $1$. Occupation $h$ has an exogenous training cost $x(h) \ge 0$ in units of output. The set of training costs is an interval $[0, X]$ (condition [R]).
- **Production.** Output is $f(k, \lambda)$, where $\lambda$ is the distribution of the population over occupations; $f$ is continuous, strictly quasiconcave and homogeneous of degree one. If, for some set $D \subseteq [0, X]$ of positive Lebesgue measure, no one occupies an occupation with training cost in $D$, then no output can be produced (condition [E]).
- **Prices.** The rate of interest $r > -1$ is exogenous and constant. For a wage function $w = (w(h))_{h \in \mathcal H}$, let $c(w, r)$ be the unit cost of output; $w$ is a *supporting price* if $c(w, r) = 1$.
- **Families.** A continuum of identical families $i \in [0, 1]$ has one member in each generation. A member with consumption $c$, whose child has wealth $y'$ and value $V$, has utility

    $$U(c) + \delta\bigl[\theta V + (1 - \theta) W(y')\bigr], \qquad \delta \in (0, 1), \quad \theta \in [0, 1],$$

    where $U$ and $W$ are smooth, increasing and strictly concave, and $U'(c) \to \infty$ as $c \to 0$.

- **Bequests.** A member of generation $t$ with financial bequest $b$ and occupation $h$ has wealth $y = (1 + r) b + w_t(h)$, and chooses a financial bequest $b' \ge 0$ and an occupation $h'$ for her child to maximize $U(y - x(h') - b') + \delta[\theta V_{t+1}(y') + (1 - \theta) W(y')]$, where $y' = (1 + r) b' + w_{t+1}(h')$.

**Definition.** A *competitive equilibrium* is a sequence of wage functions $w_t$, bequests and occupations of every family, value functions $V_t$ and occupational distributions $\lambda_t$ such that each member chooses optimally, the choices aggregate to $\lambda_t$, $w_t$ is a supporting price at which $(\lambda_t, k_t)$ maximizes profit for some $k_t$, and $V_t(y)$ is the maximized value at wealth $y$.

Here $t = 0, 1, 2, \dots$ indexes generations, $w_t$ is the wage function of generation $t$, $\lambda_t$ is the distribution of generation $t$ over occupations, $k_t$ is the physical capital used in generation $t$, and $V_t$ is the value of a member of generation $t$ as a function of her wealth.

## Depends on

None.

## Proof depends on

None.

## Sources
- D. Mookherjee and D. Ray, "Inequality and markets: some implications of occupational diversity", *American Economic Journal: Microeconomics* 2(4):38–76, 2010, <https://doi.org/10.1257/mic.2.4.38> (version read: the typeset journal article): Section I (occupations and training, conditions [R] and [E], production, prices, families (1), bequests (2) and equilibrium).
