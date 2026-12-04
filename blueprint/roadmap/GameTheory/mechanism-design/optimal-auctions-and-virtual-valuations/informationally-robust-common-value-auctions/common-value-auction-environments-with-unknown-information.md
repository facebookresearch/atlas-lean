# Common-value auction environments with unknown information

A seller has one unit of a good and there are $N \ge 2$ bidders. The bidders share a common value $v \ge 0$ for the good, distributed according to a distribution function $H$ whose support $V$ is bounded, with minimum $\underline v$ and maximum $\bar v > \underline v$. A bidder who receives the good with probability $q_i$ and pays $t_i$ gets $v q_i - t_i$. The good costs $c \ge 0$ to produce, the seller's profit from allocations $q = (q_1, \dots, q_N)$ and transfers $t = (t_1, \dots, t_N)$ is $\sum_i (t_i - c q_i)$, and the expected value under $H$ is larger than $c$.

For a distribution function $F$ on $\mathbb{R}$, $F^{-1}(\alpha) = \min\{x : F(x) \ge \alpha\}$ is its quantile function. Let $g_N(x) = x^{N-1}e^{-x}/(N-1)!$ for $x \ge 0$ and let $G_N$ be the corresponding distribution function, that of the sum of $N$ independent standard exponential random variables. The environment satisfies the *left-tail assumption*: there are $\epsilon > 0$ and $\phi > 1$ with $H^{-1}(G_N(x)) - \underline v \le x^\phi$ for all $x \in [0, \epsilon]$; and, if $\underline v > c$, there is $\epsilon > 0$ such that for all $0 \le x' < x \le \epsilon$

$$
\frac{H^{-1}(G_N(x)) - c}{H^{-1}(G_N(x')) - c} \le \exp(x - x').
$$

A distribution $F_1$ is a *mean-preserving spread* of $F_2$ if there are random variables $X_1 \sim F_1$ and $X_2 \sim F_2$ on one probability space with $\mathbb{E}[X_1 \mid X_2] = X_2$. An *information structure* $S$ consists of a measurable space $S_i$ of signals for each bidder, a probability measure $\pi$ on $S = \prod_i S_i$ and a measurable function $w : S \to \mathbb{R}$, the interim expected value, such that $H$ is a mean-preserving spread of the distribution of $w(s)$ under $\pi$.

A *mechanism* $M$ consists of a measurable space $M_i$ of messages for each bidder and measurable maps $q_i : M \to [0, 1]$ and $t_i : M \to \mathbb{R}$ on $M = \prod_i M_i$ with $\sum_i q_i \le 1$ and each $t_i$ bounded below. It is *participation secure*: for every $i$ there is a message $0_i \in M_i$ with $v q_i(0_i, m_{-i}) - t_i(0_i, m_{-i}) \ge 0$ for all $v \in V$ and $m_{-i}$. Throughout, mechanisms are participation secure.

A strategy of bidder $i$ is a transition kernel $\beta_i$ from $S_i$ to $M_i$, and a profile $\beta$ gives each $s$ the product measure $\beta(dm \mid s) = \prod_i \beta_i(s_i)$. Bidder $i$'s payoff is

$$
U_i(M, S, \beta) = \int_S \int_M \big(w(s) q_i(m) - t_i(m)\big)\,\beta(dm \mid s)\,\pi(ds),
$$

$\beta$ is a (Bayes Nash) *equilibrium* if no bidder gains by changing only his own strategy, and $B(M, S)$ is the set of equilibria. Expected profit is

$$
\Pi(M, S, \beta) = \int_S \int_M \sum_i \big(t_i(m) - c q_i(m)\big)\,\beta(dm \mid s)\,\pi(ds).
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- Benjamin Brooks and Songzi Du, "Optimal Auction Design with Common Values: An Informationally Robust Approach", Econometrica 89(3) (2021), 1313–1360, doi:10.3982/ECTA16297, Sections 2.1–2.4 (pp. 1317–1319).
