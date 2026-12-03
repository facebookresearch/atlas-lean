# Probability of the systemic event without control

Consider the [interbank lending game and the systemic event](interbank-lending-game-and-the-systemic-event.md) without control, $\alpha^i \equiv 0$, started from $X^i_0 = 0$ for all $i$, with default level $D < 0$ and horizon $T > 0$. Let $\Phi$ be the standard normal distribution function.

**Theorem.**

1. The average reserve is $\bar X_t$ $= \sigma \rho W^0_t$ $+ \frac{\sigma \sqrt{1 - \rho^2}}{N} \sum_{i=1}^N W^i_t$; it does not depend on the lending rate $a$.
2. The probability of the systemic event is

    $$
    P\Big( \min_{0 \le t \le T} \bar X_t \le D \Big) = 2 \Phi\Big( \frac{D}{\sigma \sqrt{T}} \sqrt{\frac{N}{N \rho^2 + 1 - \rho^2}} \Big).
    $$

3. Without common noise ($\rho = 0$) this is $2\Phi(D \sqrt{N} / (\sigma \sqrt{T}))$, and

    $$
    \lim_{N \to \infty} -\frac{1}{N} \log P(\min_{0 \le t \le T} \bar X_t \le D) = D^2 / (2 \sigma^2 T) .
    $$

4. With common noise ($\rho \ne 0$) the probability converges to $2\Phi(D / (\sigma |\rho| \sqrt{T}))$ as $N \to \infty$.

*Proof outline.* Averaging the dynamics over $i$, the interaction terms $\frac{a}{N} \sum_i (\bar X_t - X^i_t)$ cancel, which gives part 1. The process $\bar X$ is then $\sigma_N B$ for a standard Brownian motion $B$, with $\sigma_N^2 = \sigma^2 (\rho^2 + (1 - \rho^2)/N)$, so part 2 follows from the law of the running maximum of $-B$: $P(\min_{t \le T} B_t \le x) = P(\max_{t \le T} (-B_t) \ge -x)$ $= P(|B_T| \ge |x|) = 2 \Phi(x / \sqrt{T})$ for $x < 0$, at $x = D / \sigma_N$. Part 3 is the case $\rho = 0$, $\sigma_N = \sigma / \sqrt{N}$, with the Gaussian tail asymptotics $\log \Phi(-x) \sim -x^2/2$ as $x \to \infty$, which follow from the bounds $\frac{x}{1 + x^2} \varphi(x) \le \Phi(-x) \le \frac{\varphi(x)}{x}$ for $x > 0$, $\varphi$ the standard normal density (differentiate $\varphi(x)/x - \Phi(-x)$ and $\Phi(-x) - \frac{x}{1 + x^2} \varphi(x)$, which tend to $0$ at infinity and are monotone). Part 4 follows from $\sigma_N \to \sigma |\rho|$ and the continuity of $\Phi$.

## Depends on

- [Interbank lending game and the systemic event](interbank-lending-game-and-the-systemic-event.md): the dynamics, the default level and the systemic event.

## Proof depends on

- The cancellation of part 1, the tail bounds of part 3 and the limit of part 4 are the steps given in the proof outline on the page.
- [Lévy's characterisation of Brownian motion](../../../../Probability/stochastic-calculus/it-s-formula/is-brownian-real-of-martingale-sq-sub.md): $\bar X / \sigma_N$ is a continuous martingale with quadratic variation $t$, hence a standard Brownian motion (parts 1–2).
- [The running maximum has the law of $|B_t|$](../../../../Probability/stochastic-calculus/strong-markov-property-and-reflection-principle/map-i-sup-eq-map-abs.md): applied to $-B$ (part 2).

## Sources

- R. Carmona, J.-P. Fouque and L.-H. Sun, “Mean field games and systemic risk”, *Communications in Mathematical Sciences* 13(4) (2015), 911–933, <https://doi.org/10.4310/CMS.2015.v13.n4.a4>; publisher-hosted version of record: <https://www.intlpress.com/site/pub/files/_fulltext/journals/cms/2015/0013/0004/CMS-2015-0013-0004-a004.pdf>: Section 2.3 (the average (2.2), the probability (2.3), the rate (2.4) and the systemic event (2.5)) and Section 2.4 (the average with common noise, its law as a scaled Brownian motion, the probability and its limit).
