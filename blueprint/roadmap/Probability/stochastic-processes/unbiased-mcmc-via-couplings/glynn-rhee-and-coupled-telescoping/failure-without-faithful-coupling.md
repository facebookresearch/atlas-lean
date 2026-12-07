# Non-termination and bias failure when the meeting time is infinite

When the finite-meeting-time hypothesis fails ($\tau = \infty$ almost surely), the coupled unbiased MCMC series $H_k(X, Y)$ fails to terminate and diverges in $L^2$ and with positive probability, while deterministic truncation at $m$ retains burn-in bias $\mathbb{E}[h(X_m)] - \pi(h)$.

Let $(X_t)_{t \ge 0}$ and $(Y_t)_{t \ge 0}$ be lag-$1$ coupled copies of a Markov kernel $P$ started from $\pi_0$ with $X_t \stackrel{d}{=} Y_t$, and consider the partial telescoping sums $H_k^{(m)} = h(X_k) + \sum_{t=k+1}^m (h(X_t) - h(Y_{t-1}))$ for $m \ge k$.

1. (Periodic chain obstruction with $\tau = \infty$) On $\mathcal{X} = \{0, 1\}$ with period-$2$ matrix $P = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, $X_0 = Y_0 = 0$, and $h(x) = x$, the natural deterministic lag-$1$ coupling is faithful, yet periodicity forces $X_t = t \bmod 2$ and $Y_{t-1} = (t - 1) \bmod 2 \ne X_t$ for every $t \ge 1$ (and violates $\mathbb{E}[h(X_m)] \to \pi(h)$). Thus $\tau = \infty$ deterministically, $H_k(X, Y)$ never terminates, and for $k = 0$ the partial sums satisfy $H_0^{(m)} = m \bmod 2$, oscillating between $0$ and $1$ without converging to $\pi(h) = 1/2$.
2. (Independent ergodic chains with atomless marginals, $\tau = \infty$) Suppose $X$ and $Y$ evolve independently with atomless marginal laws $\pi_0 P^t$ for every $t \ge 0$ (so $\mathbb{P}(X_t = Y_{t-1}) = 0$ for all $t \ge 1$ and $\mathbb{P}(\tau = \infty) = 1$), converging in distribution to $\pi$ with $\operatorname{Var}_\pi(h) \in (0, \infty)$ (for continuous or $\pi$-a.e. continuous $h$). Then $D_t := h(X_t) - h(Y_{t-1})$ converges in distribution to $h(X) - h(Y')$ (with $X, Y' \sim \pi$ independent), which is non-degenerate with variance $2\operatorname{Var}_\pi(h) > 0$. Hence $D_t \not\to 0$ in probability (and not in $L^2$), so the infinite series $\sum_{t=k+1}^\infty D_t$ diverges in $L^2$ and fails to converge almost surely.
3. (Deterministic truncation bias) For any deterministic truncation horizon $m \ge k$, $\mathbb{E}[H_k^{(m)}] = \mathbb{E}[h(X_m)]$, which equals $\pi(h)$ only if the marginal chain has zero bias at time $m$.

## Proof sketch

Part 1 follows by direct evaluation: $h(X_t) - h(Y_{t-1}) = (-1)^{t-1}$, so $H_0^{(m)} = \sum_{t=1}^m (-1)^{t-1} = m \bmod 2$. In part 2, independence and atomless marginals yield $\mathbb{P}(X_t = Y_{t-1}) = \int \mathbb{P}(X_t = y) \, (\pi_0 P^{t-1})(dy) = 0$ for each $t \ge 1$, so $\mathbb{P}(\tau < \infty) \le \sum_{t=1}^\infty \mathbb{P}(X_t = Y_{t-1}) = 0$. If $\sum_{t=k+1}^\infty D_t$ converged almost surely (or in $L^2$), then $D_t \to 0$ almost surely, hence in probability, hence in distribution to $\delta_0$, contradicting weak convergence of $D_t$ to the non-degenerate law of $h(X) - h(Y')$. Part 3 is the exact finite telescoping identity.

## Depends on

- [Jacob–O'Leary–Atchadé unbiased MCMC estimator](jacob-oleary-atchade-unbiased-mcmc-estimator.md)
- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](exact-telescoping-and-zero-burn-in-bias.md)

## Proof depends on

- [Jacob–O'Leary–Atchadé unbiased MCMC estimator](jacob-oleary-atchade-unbiased-mcmc-estimator.md)
- [Exact telescoping and zero burn-in bias of coupled unbiased MCMC](exact-telescoping-and-zero-burn-in-bias.md)

## Sources

- P. E. Jacob, J. O'Leary, and Y. F. Atchadé, *Unbiased Markov chain Monte Carlo methods with couplings*, Journal of the Royal Statistical Society Series B 82(3) (2020), 543–600, §2.1 and §3.1, [DOI:10.1111/rssb.12336](https://doi.org/10.1111/rssb.12336).
- P. W. Glynn and C.-H. Rhee, *Exact estimation for Markov chain equilibrium expectations*, Journal of Applied Probability 51A (2014), 377–389, §2, [DOI:10.1239/jap/1417528487](https://doi.org/10.1239/jap/1417528487).
