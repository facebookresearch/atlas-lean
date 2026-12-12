# Chakraborty–Harbaugh comparative cheap talk

When the state has several symmetric dimensions, a sender of any bias can credibly rank the dimensions, and the information conveyed by the ranking approaches full revelation as the number of dimensions grows.

**Setting.** The state is $\theta=(\theta_1,\dots,\theta_N)$, $N\ge2$, with i.i.d. components with continuous density on a bounded interval. The receiver chooses $a=(a_1,\dots,a_N)$ with payoff $\sum_iu(a_i,\theta_i)$; the sender's payoff is $\sum_iv(a_i,\theta_i)$. Both $u$ and $v$ have strictly increasing differences, and the receiver's optimal $a_i$ is increasing in her belief about $\theta_i$ in first-order stochastic dominance.

**Theorem (Chakraborty and Harbaugh 2007).**

- There is a ranking equilibrium: the sender reveals a permutation $r$ with $\theta_{r(1)}\ge\dots\ge\theta_{r(N)}$, and the receiver assigns to the dimension of rank $k$ the optimal action $\alpha_k$ against the $k$-th order statistic, with $\alpha_1\ge\dots\ge\alpha_N$.
- The receiver's expected loss per dimension relative to full information tends to $0$ as $N\to\infty$.

Credibility follows from increasing differences: for any permutation $\sigma$,

$$
\sum_iv(\alpha_{\mathrm{rank}(i)},\theta_i)\ge\sum_iv(\alpha_{\sigma(\mathrm{rank}(i))},\theta_i).
$$

## Expansion

- Symmetry makes every misreport a permutation of the truthful action vector.
- A rearrangement inequality for functions with increasing differences shows assortative matching of actions to states is optimal for the sender.
- Order statistics of i.i.d. draws concentrate around quantiles, so the per-dimension posterior variance vanishes as $N$ grows.

## Depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Proof depends on

- [Sender–receiver cheap-talk game](sender-receiver-cheap-talk-game.md)

## Sources

- [Chakraborty, A. and Harbaugh, R. (2007). Comparative cheap talk. Journal of Economic Theory 132, 70–94](https://doi.org/10.1016/j.jet.2005.07.003)
