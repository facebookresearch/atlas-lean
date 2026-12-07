# Jacob–O'Leary–Atchadé unbiased MCMC estimator

Given a lag-$1$ faithful coupling $(X_t, Y_{t-1})$ with almost surely finite meeting time $\tau$ and a test function $h$, the Jacob–O'Leary–Atchadé estimator adds a finite coupled bias-correction sum to $h(X_k)$ so that its expectation equals the stationary mean $\pi(h)$.

Let $(X_t)_{t \ge 0}$ and $(Y_t)_{t \ge 0}$ be lag-$1$ faithfully coupled Markov chains with transition kernel $P$, initial law $\pi_0$, and almost surely finite meeting time $\tau = \inf\{t \ge 1 : X_t = Y_{t-1}\}$ such that $X_t = Y_{t-1}$ for all $t \ge \tau$. For a measurable observable $h : \mathcal{X} \to \mathbb{R}$ and any burn-in index $k \ge 0$, the **Jacob–O'Leary–Atchadé coupled unbiased MCMC estimator** is

$$
H_k(X, Y) := h(X_k) + \sum_{t=k+1}^{\tau - 1} \bigl(h(X_t) - h(Y_{t-1})\bigr),
$$

with the convention that the sum is $0$ whenever $\tau \le k + 1$. More generally, for integers $0 \le k \le m$, the **time-averaged unbiased MCMC estimator** is

$$
H_{k:m}(X, Y) := \frac{1}{m - k + 1} \sum_{\ell=k}^{m} H_\ell(X, Y),
$$

which requires simulating the coupled pair only up to the finite random horizon $\max(m, \tau)$.

## Depends on

- [Lagged faithful coupling of Markov chains](lagged-faithful-coupling-of-markov-chains.md)
- [Glynn–Rhee randomized telescoping estimator](glynn-rhee-randomized-telescoping-estimator.md)

## Proof depends on

- [Lagged faithful coupling of Markov chains](lagged-faithful-coupling-of-markov-chains.md)
- [Glynn–Rhee randomized telescoping estimator](glynn-rhee-randomized-telescoping-estimator.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §2.1, Eq. (2) and Eq. (4), [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
