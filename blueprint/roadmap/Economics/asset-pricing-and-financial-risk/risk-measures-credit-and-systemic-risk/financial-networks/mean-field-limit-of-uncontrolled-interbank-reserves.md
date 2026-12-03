# Mean-field limit of uncontrolled interbank reserves

Consider the [interbank lending game](interbank-lending-game-and-the-systemic-event.md) without control and without common noise: for independent standard Brownian motions $W^1, \dots, W^N$, $a \ge 0$ and $\sigma > 0$,

$$
dX^i_t = a (\bar X_t - X^i_t) \, dt + \sigma \, dW^i_t, \qquad X^i_0 = 0, \qquad \bar X_t = \frac{1}{N} \sum_{j=1}^N X^j_t .
$$

**Theorem.**

1. $\bar X_t = \frac{\sigma}{N} \sum_{j=1}^N W^j_t$, a Brownian motion with diffusion coefficient $\sigma / \sqrt N$, whatever $a$ is.
2. For each $i$ and $t \ge 0$, $X^i_t$ is given by the formula (*) below.
3. For each fixed $i$ and $t$, as $N \to \infty$ (with $W^1, W^2, \dots$ one independent sequence), $X^i_t \to \sigma \int_0^t e^{a(s - t)} \, dW^i_s$ almost surely: the reserves become independent Ornstein–Uhlenbeck processes with long-run mean $0$.

The formula of part 2 is

$$
X^i_t = \frac{\sigma}{N} \sum_{j=1}^N W^j_t + \sigma \int_0^t e^{a(s - t)} \, dW^i_s - \frac{\sigma}{N} \sum_{j=1}^N \int_0^t e^{a(s - t)} \, dW^j_s . \qquad (*)
$$

*Proof.*

1. Averaging the equations over $i$, the drifts cancel since $\sum_i (\bar X_t - X^i_t) = 0$, so $d\bar X_t = \frac{\sigma}{N} \sum_j dW^j_t$ with $\bar X_0 = 0$. The sum has independent centered Gaussian increments of variance $\sigma^2 (t - s)/N$.
2. $Y^i = X^i - \bar X$ satisfies $dY^i_t = -a Y^i_t \, dt + \sigma (dW^i_t - \frac{1}{N} \sum_j dW^j_t)$ with $Y^i_0 = 0$, so $d(e^{a t} Y^i_t)$ $= \sigma e^{a t} (dW^i_t - \frac{1}{N} \sum_j dW^j_t)$, and integrating gives the formula with part 1.
3. If $t = 0$, every term vanishes. Let $t > 0$, and let $Z_j$ stand for either $W^j_t$ or $\int_0^t e^{a(s - t)} \, dW^j_s$, $j \ge 1$. These are independent and identically distributed, centered and square integrable, with variance $v > 0$ ($v = t$, respectively $v = \int_0^t e^{2a(s - t)} \, ds$). Their positive parts $Z_j^+$ are independent, nonnegative and square integrable, with common mean $\mu = \mathbb{E}[Z_1^+] = \mathbb{E}|Z_1|/2 > 0$ and variance $\operatorname{Var}(Z_j^+) \le \mathbb{E}[Z_1^2] = v$ $= (v / \mu) \, \mu$. Their total mean $n \mu$ tends to $\infty$. By the [strong law for nonnegative, non-identically distributed variables](../../../../Probability/laws-of-large-numbers/ae-tendsto-sum-div-sum-integral.md) with $B = \mu$ and $C = v / \mu$, $\frac{1}{n} \sum_{j \le n} Z_j^+ \to \mu$ almost surely. The same holds for the negative parts $Z_j^-$, whose mean is also $\mu$ because $\mathbb{E}[Z_1] = 0$. Hence $\frac{1}{n} \sum_{j \le n} Z_j \to 0$ almost surely, and part 3 follows from (*). $\square$

## Depends on

- [Interbank lending game and the systemic event](interbank-lending-game-and-the-systemic-event.md): the reserve dynamics.

## Proof depends on

- [Strong law for nonnegative, non-identically distributed variables](../../../../Probability/laws-of-large-numbers/ae-tendsto-sum-div-sum-integral.md): applied to the positive and negative parts in part 3.
- [Itô's formula for Itô processes with locally integrable coefficients](../../../../Probability/stochastic-calculus/it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md): the product $e^{a t} Y^i_t$ (variation of constants, part 2).
- [Wiener integrals of deterministic integrands are Gaussian](../../../../Probability/stochastic-calculus/it-integral/wiener-integrals-of-deterministic-integrands-are-gaussian.md): part 2 with the single deterministic integrand $f = e^{a(\cdot - t)} \mathbf{1}_{[0, t]}$ (and $f = \mathbf{1}_{[0, t]}$ for $W^j_t$), so the variables entering the strong law are independent, identically distributed and square integrable (part 3).

## Sources

- R. Carmona, J.-P. Fouque and L.-H. Sun, “Mean field games and systemic risk”, *Communications in Mathematical Sciences* 13(4) (2015), 911–933, <https://doi.org/10.4310/CMS.2015.v13.n4.a4>; publisher-hosted version of record: <https://www.intlpress.com/site/pub/files/_fulltext/journals/cms/2015/0013/0004/CMS-2015-0013-0004-a004.pdf>: Section 2.2, the average (2.2), the explicit solution for $X^i_t$ and the mean-field limit, which the source places in the theory of propagation of chaos.
