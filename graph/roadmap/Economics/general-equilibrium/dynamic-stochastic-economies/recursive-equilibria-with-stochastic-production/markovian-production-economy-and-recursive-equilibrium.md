# Markovian production economy and recursive equilibrium

Time is $t = 0, 1, 2, \dots$. Exogenous shocks $z_t$ take values in a complete separable metric space $Z$ and follow a first-order Markov process with transition probability $P(\cdot \mid z)$ on the Borel $\sigma$-algebra of $Z$; $(\mathcal F_t)$ is its natural filtration and $z^t = (z_0, \dots, z_t)$ a date event. There are $H \ge 1$ types of infinitely lived agents and $L \ge 1$ perishable commodities. Agent $h$ has endowments $\omega_h(z) \in \mathbb{R}^L_+$, a measurable function of the current shock, a Bernoulli utility $u_h(z, x)$ jointly measurable in the current shock and the consumption bundle, a discount factor $\delta \in (0, 1)$ common to all agents, and expected utility

$$U_h = \mathbb E_0\bigl[\sum_{t \ge 0} \delta^t u_h(z_t, x_{h,t})\bigr]$$

over admissible consumption processes: $\mathcal F_t$-adapted, nonnegative, and almost surely bounded by one constant uniform over time and commodities. The utilities are assumed well defined: for every initial shock, every agent and every admissible consumption process, the discounted sum is almost surely summable and its sum is integrable, so $U_h$ is the finite expectation of that sum.

Intraperiod production is a correspondence $Y : Z \rightrightarrows \mathbb{R}^L$ with constant returns to scale, measurable in the sense that $\{z : Y(z) \cap V \neq \emptyset\}$ is measurable for every open $V$. Intertemporally, each agent $h$ has $J$ linear storage technologies: technology $(h, j)$ takes inputs $a^0_{hj}(z) \in \mathbb{R}^L_+$ at shock $z$ and yields outputs $a^1_{hj}(z') \in \mathbb{R}^L_+$ at the next shock $z'$. These are the columns of the matrices $A^0_h(z)$ and $A^1_h(z')$, measurable in the shock, operated at levels $\alpha_h(z^t) \in \mathbb{R}^J_+$. The *capital goods* are the commodities $l$ with $\sum_{h, j} a^1_{hjl}(z) > 0$ for some $z$. Write $K^U$ for the holdings in $\mathbb{R}^{HL}_+$ that are zero outside capital goods, and $f_h(z)$ for the capital-good part of $\omega_h(z)$. There are complete spot markets with prices $p(z^t)$.

Given initial capital holdings in $K^U$, a *sequential competitive equilibrium* is an adapted process of prices $\bar p_t$, consumptions and storage levels $(\bar x_{h,t}, \bar\alpha_{h,t})_h$ and production plans $\bar y_t$ such that, at every date event:

1. markets clear:

    $$\sum_h \bigl(\bar x_h(z^t) + A^0_h(z_t) \bar\alpha_h(z^t) - \omega_h(z_t) - A^1_h(z_t) \bar\alpha_h(z^{t-1})\bigr) = \bar y(z^t);$$

2. $\bar y(z^t)$ maximizes $\bar p(z^t) \cdot y$ over $Y(z_t)$;
3. each agent's plan is one of the following plans and maximizes $U_h$ over them: plans with admissible consumption and adapted nonnegative storage levels satisfying

    $$\bar p(z^t) \cdot \bigl(x_h(z^t) + A^0_h(z_t)\alpha_h(z^t) - \omega_h(z_t) - A^1_h(z_t)\alpha_h(z^{t-1})\bigr) \le 0$$

    at every date event.

Fix an endogenous state space $K \subseteq K^U$ and let $S = Z \times K$. A *recursive equilibrium* consists of functions $F_\alpha : S \to \mathbb{R}^{HJ}_+$, $F_x : S \to \mathbb{R}^{HL}_+$ and $F_p : S \to \Delta^{L-1}$ such that, for every initial shock and every initial capital holding in $K$, there is a sequential competitive equilibrium with

$$s(z^t) = \bigl(z_t, (A^1_h(z_t)\bar\alpha_h(z^{t-1}) + f_h(z_t))_h\bigr) \in S$$

and $\bar p(z^t) = F_p(s(z^t))$, $\bar x(z^t) = F_x(s(z^t))$, $\bar\alpha(z^t) = F_\alpha(s(z^t))$ at every date event.

At $t = 0$ the inherited storage output is taken to be the excess of the initial holdings over $f_h(z_0)$, so $s(z^0)$ carries exactly the initial holdings. Processes are functions of shock paths, and the conditions above are imposed on every path starting at the given initial shock. A recursive equilibrium is a sequential equilibrium whose choices and prices are functions of the current shock and the current capital holdings.

## Sources

- J. Brumm, D. Kryczka and F. Kubler, "Recursive equilibria in dynamic economies with stochastic production", *Econometrica* 85(5):1467–1499, 2017, <https://doi.org/10.3982/ECTA13047>: Section 2.1 (the Markovian production economy and sequential competitive equilibrium (A)–(C)) and Section 2.2 (recursive equilibrium). At $t = 0$ the source writes the excess of initial capital over $f_h(z_0)$ as $A^1_h(z_0)\alpha_h(z_{-1})$.
