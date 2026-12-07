# Incomplete information as extra discounting

In the setting of [higher-order belief weights in a forward-looking beauty contest](higher-order-belief-weights-in-a-forward-looking-beauty-contest.md), with $\alpha, \gamma > 0$, $\delta = \gamma + \alpha$, a horizon $T \ge 1$, a vector space $V$, $\Theta \in V$ and a linear average
expectation operator $\bar E$, let $a_0$ be the period-$0$ outcome defined there by the source's recursion (16).

1. *Exponential hierarchy* (Proposition 5). Suppose $\bar E^2\Theta = \lambda\bar E\Theta$ for some scalar $\lambda$. Then, with $\delta' = \gamma + \alpha\lambda$,

    $$a_0 = \delta\,\delta'^{\,T-1}\,\bar E\Theta,$$

    which is the outcome of the complete-information recursion $a_t = \delta\bar Ea_{t+1}$ when the factor $\delta$ is replaced by $\delta'$ at every date $t \le T - 2$.

2. *A Gaussian example.* Let $z \sim N(0, \sigma_z^2)$ and, for each agent $i$, $\omega_i = z + v_i$ with $v_i \sim N(0, \sigma_v^2)$ independent across agents and of $z$, and let $\Theta = z + \eta$ with $\eta$ independent of
    $(z, (v_i))$ and of mean $0$. Let $\bar E$ map a random variable $X$ in the span of $z$ and $\eta$ to the cross-sectional average of $\mathbb E[X \mid \omega_i]$. Then $\bar E^2\Theta = \lambda\bar E\Theta$ with

    $$\lambda = \frac{\sigma_v^{-2}}{\sigma_v^{-2} + \sigma_z^{-2}} \in (0, 1) .$$

3. *Corollary 2.* For $\lambda < 1$, the gap $\delta - \delta' = \alpha(1 - \lambda)$ is strictly increasing in $\alpha$, and the attenuation ratio $a_0$ relative to its complete-information value $\delta^T\bar E\Theta$ is
    $(\delta'/\delta)^{T-1}$, strictly decreasing in $T$ when $\bar E\Theta \ne 0$.

*Proof.*

- *Part 1.* By induction $\bar E^h\Theta = \lambda^{h-1}\bar E\Theta$ for $h \ge 1$. The linked page gives $a_0 = \sum_{h=1}^T\chi_{h,T}\bar E^h\Theta$ with $\chi_{h,T} = \delta\binom{T-1}{h-1}\gamma^{T-h}\alpha^{h-1}$, so by the binomial theorem

    $$a_0 = \delta\sum_{h=1}^T\binom{T-1}{h-1}\gamma^{T-h}(\alpha\lambda)^{h-1}\bar E\Theta = \delta(\gamma + \alpha\lambda)^{T-1}\bar E\Theta .$$

    The recursion with factor $\delta$ at $t = T - 1$ and $\delta'$ at the earlier dates gives the same product.

- *Part 2.* The pair $(z, \omega_i)$ is Gaussian, so $\mathbb E[z \mid \omega_i] = \lambda\omega_i$, and $\mathbb E[\eta \mid \omega_i] = 0$. The cross-sectional average of $\lambda\omega_i$ given $z$ is $\lambda z$, so $\bar E\Theta = \lambda z$, and
    applying the same computation to $\lambda z$ gives $\bar E^2\Theta = \lambda^2z = \lambda\bar E\Theta$. Since $\sigma_v, \sigma_z > 0$, $\lambda \in (0, 1)$.

- *Part 3.* $\delta - \delta' = \alpha(1 - \lambda)$, and $\delta' < \delta$ when $\lambda < 1$. $\square$

The source states Proposition 5 and Corollary 2 for this example and explains the result through the linear structure of the belief hierarchy; this page
derives it from the binomial weights of the linked page. Its extension with learning, in its online appendix, is not stated here.

## Depends on

- [Higher-order belief weights in a forward-looking beauty contest](higher-order-belief-weights-in-a-forward-looking-beauty-contest.md)

## Proof depends on

None.

## Sources

- G.-M. Angeletos and C. Lian, "Forward guidance without common knowledge", *American Economic Review* 108(9):2477–2512, 2018, <https://doi.org/10.1257/aer.20161996>, Section IV.E, the example, Proposition 5 and Corollary 2 (pp.2498–2499).
