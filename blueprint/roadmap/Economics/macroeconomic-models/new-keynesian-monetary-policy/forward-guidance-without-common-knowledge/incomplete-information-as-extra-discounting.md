# Incomplete information as extra discounting

In the setting of [higher-order belief weights in a forward-looking beauty contest](higher-order-belief-weights-in-a-forward-looking-beauty-contest.md), with $\alpha, \gamma > 0$, $\delta = \gamma + \alpha$, a horizon $T \ge 1$, a vector space $V$, $\Theta \in V$ and a linear average
expectation operator $\bar E$, let $a_0$ be the period-$0$ outcome defined there by the source's recursion (16).

1. *Exponential hierarchy* (Proposition 5). Suppose $\bar E^2\Theta = \lambda\bar E\Theta$ for some scalar $\lambda$. Then, with $\delta' = \gamma + \alpha\lambda$,

    $$a_0 = \delta\,\delta'^{\,T-1}\,\bar E\Theta,$$

    which is the outcome of the complete-information recursion $a_t = \delta\bar Ea_{t+1}$ when the factor $\delta$ is replaced by $\delta'$ at every date $t \le T - 2$.

2. *A Gaussian example.* Let $z \sim N(0, \sigma_z^2)$ and, for each agent $i$, $\omega_i = z + v_i$ with $v_i \sim N(0, \sigma_v^2)$ independent across agents and of $z$, and let $\Theta = z + \eta$ with $\eta$ independent of
    $(z, (v_i))$ and of mean $0$. Let $\bar E$ map a random variable $X$ in the span of $z$ and $\eta$ to the cross-sectional average of $\mathbb E[X \mid \omega_i]$. Then $\bar E^2\Theta = \lambda\bar E\Theta$ with

    $$\lambda = \frac{\sigma_v^{-2}}{\sigma_v^{-2} + \sigma_z^{-2}} \in (0, 1) .$$

3. *Corollary 2.* For $0 < \lambda < 1$ (as in part 2), the gap $\delta - \delta' = \alpha(1 - \lambda)$ is strictly increasing in $\alpha$, and the attenuation ratio $a_0$ relative to its complete-information value $\delta^T\bar E\Theta$ is
    $(\delta'/\delta)^{T-1}$, strictly decreasing in $T$ when $\bar E\Theta \ne 0$.

The source states Proposition 5 and Corollary 2 for this example and explains the result through the linear structure of the belief hierarchy. Its extension with learning, in its online appendix, is not stated here.

## Depends on

- [Higher-order belief weights in a forward-looking beauty contest](higher-order-belief-weights-in-a-forward-looking-beauty-contest.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and C. Lian, "Forward guidance without common knowledge", *American Economic Review* 108(9):2477–2512, 2018, <https://doi.org/10.1257/aer.20161996>, Section IV.E, the example, Proposition 5 and Corollary 2 (pp.2498–2499).
