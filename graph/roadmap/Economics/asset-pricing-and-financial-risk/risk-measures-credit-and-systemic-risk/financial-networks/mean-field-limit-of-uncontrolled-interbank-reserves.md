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


## Depends on

- [Interbank lending game and the systemic event](interbank-lending-game-and-the-systemic-event.md): the reserve dynamics.

## Proof depends on

- [Strong law for nonnegative, non-identically distributed variables](../../../../Probability/laws-of-large-numbers/ae-tendsto-sum-div-sum-integral.md): applied to the positive and negative parts in part 3.
- [Itô's formula for Itô processes with locally integrable coefficients](../../../../Probability/stochastic-calculus/it-s-formula/ito-formula-for-ito-processes-time-dependent-loc.md): the product $e^{a t} Y^i_t$ (variation of constants, part 2).
- [Wiener integrals of deterministic integrands are Gaussian](../../../../Probability/stochastic-calculus/it-integral/wiener-integrals-of-deterministic-integrands-are-gaussian.md): Gaussian law and variance of each integral $\int_0^t e^{a(s - t)} \, dW^j_s$ (independence across $j$ follows from independence of the Brownian motions $W^j$; part 3).

## Sources

- R. Carmona, J.-P. Fouque and L.-H. Sun, “Mean field games and systemic risk”, *Communications in Mathematical Sciences* 13(4) (2015), 911–933, <https://doi.org/10.4310/CMS.2015.v13.n4.a4>; publisher-hosted version of record: <https://www.intlpress.com/site/pub/files/_fulltext/journals/cms/2015/0013/0004/CMS-2015-0013-0004-a004.pdf>: Section 2.2, the average (2.2), the explicit solution for $X^i_t$ and the mean-field limit, which the source places in the theory of propagation of chaos.
