# L-lag unbiased MCMC estimator

Coupling two chains with a general lag $L \ge 1$ produces an unbiased estimator $H_{k:m}^{(L)}$ whose bias-correction term evaluates only every $L$-th step and vanishes whenever the meeting time $\tau^{(L)}$ does not exceed $k + L$.

Let $(X_t, Y_{t-L})_{t \ge L}$ be an $L$-lag faithful coupling ($L \ge 1$) of $P$ with initial law $\pi_0$, invariant measure $\pi$, and meeting time $\tau^{(L)} = \inf\{t \ge L : X_t = Y_{t-L}\}$. For any burn-in $k \ge 0$ and measurable $h : \mathcal{X} \to \mathbb{R}$, define the **$L$-lag coupled unbiased estimator**

$$
H_k^{(L)}(X, Y) := h(X_k) + \sum_{j=1}^{\lfloor (\tau^{(L)} - 1 - k)/L \rfloor} \bigl(h(X_{k + j L}) - h(Y_{k + (j-1) L})\bigr),
$$

with empty sum $0$ when $\tau^{(L)} \le k + L$, and its time average $H_{k:m}^{(L)} := \frac{1}{m - k + 1} \sum_{\ell=k}^m H_\ell^{(L)}(X, Y)$ for $0 \le k \le m$. Under the same uniform $(2+\eta)$-moment bound on $h(X_t)$ and summable tail $\sum_{j=1}^\infty \mathbb{P}(\tau^{(L)} > k + jL)^{\eta/(2(2+\eta))} < \infty$ together with $\mathbb{E}[h(X_t)] \to \pi(h)$, $H_k^{(L)}$ and $H_{k:m}^{(L)}$ lie in $L^2$ and satisfy

$$
\mathbb{E}\bigl[H_k^{(L)}(X, Y)\bigr] = \mathbb{E}\bigl[H_{k:m}^{(L)}(X, Y)\bigr] = \pi(h).
$$

## Proof sketch

For every integer $M \ge 1$, the truncated sum $h(X_k) + \sum_{j=1}^M (h(X_{k+jL}) - h(Y_{k+(j-1)L}))$ has expectation $\mathbb{E}[h(X_k)] + \sum_{j=1}^M (\mathbb{E}[h(X_{k+jL})] - \mathbb{E}[h(X_{k+(j-1)L})]) = \mathbb{E}[h(X_{k+ML})]$ since $Y_s \stackrel{d}{=} X_s$. Faithfulness makes the $j$-th increment vanish on $\{\tau^{(L)} \le k + jL\}$, and Hölder's inequality gives $L^2$ convergence as $M \to \infty$, identifying $\mathbb{E}[H_k^{(L)}] = \lim_{M \to \infty} \mathbb{E}[h(X_{k+ML})] = \pi(h)$.

## Depends on

- [Lagged faithful coupling of Markov chains](../glynn-rhee-and-coupled-telescoping/lagged-faithful-coupling-of-markov-chains.md)
- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)

## Proof depends on

- [Lagged faithful coupling of Markov chains](../glynn-rhee-and-coupled-telescoping/lagged-faithful-coupling-of-markov-chains.md)
- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](../glynn-rhee-and-coupled-telescoping/exact-telescoping-and-zero-burn-in-bias.md)
- [Finite moments and variance bounds for coupled unbiased MCMC](finite-moments-and-variance-of-coupled-mcmc.md)

## Sources

- N. Biswas, P. E. Jacob, and P. Vanetti, *Estimating convergence of Markov chains with L-lag couplings*, Advances in Neural Information Processing Systems 32 (2019), 7391–7401, §3, [NeurIPS Proceedings](https://proceedings.neurips.cc/paper/2019/hash/aec851e565646f6835e915293381e20a-Abstract.html).
- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §2.1, [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
