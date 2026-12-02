# Probability of the systemic event without control

Consider the [interbank lending game and the systemic event](interbank-lending-game-and-the-systemic-event.md) without control, $\alpha^i \equiv 0$, started from $X^i_0 = 0$ for all $i$, with default level $D < 0$ and horizon $T > 0$. Let $\Phi$ be the standard normal distribution function.

**Theorem.**

1. The average reserve is $\bar X_t = \sigma \rho W^0_t + \frac{\sigma \sqrt{1 - \rho^2}}{N} \sum_{i=1}^N W^i_t$; it does not depend on the lending rate $a$.
2. The probability of the systemic event is

    $$
    P\Big( \min_{0 \le t \le T} \bar X_t \le D \Big) = 2 \Phi\Big( \frac{D}{\sigma \sqrt{T}} \sqrt{\frac{N}{N \rho^2 + 1 - \rho^2}} \Big).
    $$

3. Without common noise ($\rho = 0$) this is $2\Phi(D \sqrt{N} / (\sigma \sqrt{T}))$, and $\lim_{N \to \infty} -\frac{1}{N} \log P(\min_{0 \le t \le T} \bar X_t \le D) = D^2 / (2 \sigma^2 T)$.
4. With common noise ($\rho \ne 0$) the probability converges to $2\Phi(D / (\sigma |\rho| \sqrt{T}))$ as $N \to \infty$.

*Proof outline.* Averaging the dynamics over $i$, the interaction terms $\frac{a}{N} \sum_i (\bar X_t - X^i_t)$ cancel, which gives part 1. The process $\bar X$ is then $\sigma_N B$ for a standard Brownian motion $B$, with $\sigma_N^2 = \sigma^2 (\rho^2 + (1 - \rho^2)/N)$, so part 2 is the reflection principle for $B$ at the level $D / \sigma_N$. Part 3 is the case $\rho = 0$, $\sigma_N = \sigma / \sqrt{N}$, with the Gaussian tail asymptotics $\log \Phi(-x) \sim -x^2/2$ as $x \to \infty$. Part 4 follows from $\sigma_N \to \sigma |\rho|$ and the continuity of $\Phi$.

## Depends on

- [Interbank lending game and the systemic event](interbank-lending-game-and-the-systemic-event.md): the dynamics, the default level and the systemic event.

## Proof depends on

- The cancellation of part 1 and the limit of part 4 are the steps given in the proof outline on the page.
- Parts 2 and 3 use the prerequisites listed under Expansion.

## Expansion

A sound expansion specifies the following prerequisites and links their statements.

- A linear combination $\sum_k c_k W^k$ of independent standard Brownian motions is $(\sum_k c_k^2)^{1/2}$ times a standard Brownian motion.
- The reflection principle for Brownian motion: $P(\min_{0 \le t \le T} B_t \le x) = 2\Phi(x / \sqrt{T})$ for a standard Brownian motion $B$ and $x < 0$.
- Gaussian tail asymptotics: $\log \Phi(-x) \sim -x^2/2$ as $x \to \infty$.

## Sources

- R. Carmona, J.-P. Fouque and L.-H. Sun, “Mean field games and systemic risk”, *Communications in Mathematical Sciences* 13(4) (2015), 911–933, <https://doi.org/10.4310/CMS.2015.v13.n4.a4>; publisher-hosted version of record: <https://www.intlpress.com/site/pub/files/_fulltext/journals/cms/2015/0013/0004/CMS-2015-0013-0004-a004.pdf>: Section 2.3 (the average (2.2), the probability (2.3), the rate (2.4) and the systemic event (2.5)) and Section 2.4 (the average with common noise, its law as a scaled Brownian motion, the probability and its limit).
