# Markovian production economy and recursive equilibrium

Time is $t = 0, 1, 2, \dots$. Exogenous shocks $z_t$ take values in a complete separable metric space $Z$ and follow a first-order Markov process with transition probability $P(\cdot \mid z)$ on the Borel $\sigma$-algebra of $Z$; $(\mathcal F_t)$ is its natural filtration and $z^t = (z_0, \dots, z_t)$ a date event. There are $H$ types of infinitely lived agents and $L$ perishable commodities. Here $H,L\ge 1$ and $J\ge 0$ are integers, with agents, commodities and storage technologies indexed by finite sets. Agent $h$ has endowments $\omega_h(z) \in \mathbb{R}^L_+$, a measurable function of the current shock, and expected utility

$$U_h = \mathbb E_0\bigl[\sum_{t \ge 0} \delta^t u_h(z_t, x_{h,t})\bigr]$$

over nonnegative $\mathcal F_t$-adapted, essentially bounded consumption processes. The discount factor satisfies $0<\delta<1$, and $u_h$ is jointly measurable in the shock and consumption bundle. Essential boundedness means that there is one finite bound on consumption, uniform over all dates and commodities, almost surely under the shock law started at the initial shock. We assume explicitly that, for every initial shock, every agent and every admissible consumption process, the discounted utility series is almost surely summable and its sum is integrable; $U_h$ is the finite expectation of this sum.

Intraperiod production is a measurable correspondence $Y : Z \rightrightarrows \mathbb{R}^L$ with constant returns to scale. Measurability means that $\{z:Y(z)\cap V\ne\varnothing\}$ is Borel measurable for every open $V\subseteq\mathbb R^L$; constant returns means that $\lambda y\in Y(z)$ whenever $y\in Y(z)$ and $\lambda\ge0$. Intertemporally, each agent $h$ has $J$ linear storage technologies: technology $(h, j)$ takes inputs $a^0_{hj}(z) \in \mathbb{R}^L_+$ at shock $z$ and yields outputs $a^1_{hj}(z') \in \mathbb{R}^L_+$ at the next shock $z'$. These are the columns of the matrices $A^0_h(z)$ and $A^1_h(z')$, operated at levels $\alpha_h(z^t) \in \mathbb{R}^J_+$. Both storage matrices are measurable functions of the shock. The _capital goods_ are the commodities $l$ with $\sum_{h, j} a^1_{hjl}(z) > 0$ for some $z$. Write $K^U$ for the holdings in $\mathbb{R}^{HL}_+$ that are zero outside capital goods, and $f_h(z)$ for the capital-good part of $\omega_h(z)$. There are complete spot markets with prices $p(z^t)$.

Processes are represented on shock paths $w:\mathbb N\to Z$, with $z_t=w(t)$ and the natural filtration of the coordinate process. Conditions at every date event mean conditions at every date on every path with $w(0)=z_0$.

Given initial capital holdings in $K^U$, a _sequential competitive equilibrium_ is an adapted process of prices $\bar p_t$, consumptions and storage levels $(\bar x_{h,t}, \bar\alpha_{h,t})_h$ and production plans $\bar y_t$ such that, at every date event:

1. markets clear:

$$\sum_h \bigl(\bar x_h(z^t) + A^0_h(z_t) \bar\alpha_h(z^t) - \omega_h(z_t) - A^1_h(z_t) \bar\alpha_h(z^{t-1})\bigr) = \bar y(z^t);$$

2. $\bar y(z^t)$ belongs to $Y(z_t)$ and maximizes $\bar p(z^t) \cdot y$ over $Y(z_t)$;
3. each agent's plan is admissible and maximizes $U_h$ over all nonnegative adapted consumption and storage plans, with essentially bounded consumption, satisfying

$$\bar p(z^t) \cdot \bigl(x_h(z^t) + A^0_h(z_t)\alpha_h(z^t) - \omega_h(z_t) - A^1_h(z_t)\alpha_h(z^{t-1})\bigr) \le 0$$

at every date event.

At $t=0$, the inherited output term $A^1_h(z_0)\alpha_h(z^{-1})$ is interpreted as $k_{0,h}-f_h(z_0)$, for the given initial holding $k_0$; the same convention is used for every competing household plan.

Fix an endogenous state space $K \subseteq K^U$ and let $S = Z \times K$. A _recursive equilibrium_ consists of functions $F_\alpha : S \to \mathbb{R}^{HJ}_+$, $F_x : S \to \mathbb{R}^{HL}_+$ and $F_p : S \to \Delta^{L-1}$ such that, for every initial shock and every initial capital holding in $K$, there is a sequential competitive equilibrium with

$$s(z^t) = \bigl(z_t, (A^1_h(z_t)\bar\alpha_h(z^{t-1}) + f_h(z_t))_h\bigr) \in S$$

and $\bar p(z^t) = F_p(s(z^t))$, $\bar x(z^t) = F_x(s(z^t))$, $\bar\alpha(z^t) = F_\alpha(s(z^t))$ at every date event. The same three policies are used for every initial shock and holding, the endogenous capital state remains in $K$, and the initial state is exactly $(z_0,k_0)$.

The recursive-equilibrium type is the subtype of policy triples satisfying these defining conditions. Its definition does not assert that this subtype has an inhabitant.

A recursive equilibrium is a sequential equilibrium whose choices and prices are functions of the current shock and the current capital holdings.

## Sources

- J. Brumm, D. Kryczka and F. Kubler, "Recursive equilibria in dynamic economies with stochastic production", *Econometrica* 85(5):1467–1499, 2017, <https://doi.org/10.3982/ECTA13047>: Section 2.1 (the Markovian production economy and sequential competitive equilibrium (A)–(C)), Section 2.2 (recursive equilibrium), Section 2.3 (the example without a recursive equilibrium) and Section 3 (Assumptions 1–5, Propositions 1–2 and Theorem 1). At $t = 0$ the source writes the excess of initial capital over $f_h(z_0)$ as $A^1_h(z_0)\alpha_h(z_{-1})$.
