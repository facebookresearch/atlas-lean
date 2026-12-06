# Speed–accuracy trade-off and optimal reward-rate threshold in the unbiased DDM

In the unbiased Wiener drift–diffusion model with positive drift and intertrial delay, varying boundary separation traces a strictly monotone speed–accuracy trade-off and yields a unique reward-rate-maximizing threshold determined by an exact transcendental equation.

**Theorem.** Consider the unbiased two-boundary Wiener diffusion decision process ($z = a/2$, $v > 0$, $s > 0$) with positive total nondecision and intertrial delay $D_{\mathrm{tot}} > 0$. Set the dimensionless threshold $\tilde{z} = va / (2s^2) > 0$. Then:

1. *Strict speed–accuracy trade-off:* The error rate $\mathrm{ER}(\tilde{z}) = (1 + e^{2\tilde{z}})^{-1} \in (0, 1/2)$ is strictly decreasing in $\tilde{z}$, whereas the mean decision time $\mathrm{DT}(\tilde{z}) = (s^2/v^2)\,\tilde{z}\tanh(\tilde{z})$ is strictly increasing in $\tilde{z}$.
2. *Unique reward-rate optimum:* With no penalty delay for errors ($D_p = 0$), the expected reward rate per unit time

    $$
    \mathrm{RR}(\tilde{z}) = \frac{1 - \mathrm{ER}(\tilde{z})}{\mathrm{DT}(\tilde{z}) + D_{\mathrm{tot}}} = \frac{(1 + e^{-2\tilde{z}})^{-1}}{(s^2/v^2)\,\tilde{z}\tanh(\tilde{z}) + D_{\mathrm{tot}}}
    $$

    attains a unique global maximum on $(0, \infty)$ at the unique positive root $\tilde{z}^* > 0$ of the exact transcendental equation

    $$
    \frac{2 v^2 D_{\mathrm{tot}}}{s^2} = e^{2\tilde{z}^*} - 1 + 2\tilde{z}^*.
    $$

**Derivation.** Writing $\tilde{D} = v^2 D_{\mathrm{tot}}/s^2 > 0$ and $h(\tilde{z}) = e^{2\tilde{z}} - 1 + 2\tilde{z}$, differentiating $\mathrm{RR}(\tilde{z})$ gives

$$
\frac{d\mathrm{RR}}{d\tilde{z}} = \frac{v^2}{s^2}\,\frac{e^{2\tilde{z}}\,\bigl[2\tilde{D} - h(\tilde{z})\bigr]}{\bigl(\tilde{D}(e^{2\tilde{z}} + 1) + \tilde{z}(e^{2\tilde{z}} - 1)\bigr)^2}.
$$

Because $h(\tilde{z}) = e^{2\tilde{z}} - 1 + 2\tilde{z}$ satisfies $h(0) = 0$, $h'(\tilde{z}) = 2 e^{2\tilde{z}} + 2 > 0$, and $h(\tilde{z}) \to \infty$, the derivative changes sign from positive to negative exactly once at the unique maximizer $\tilde{z}^* > 0$.

*Derived, not stated in the cited source:* combining the error-rate formula with the optimality equation gives, in terms of the optimal error rate $\mathrm{ER}^* = (1 + e^{2\tilde{z}^*})^{-1} \in (0, 1/2)$,

$$
\frac{2 v^2 D_{\mathrm{tot}}}{s^2} = \frac{1 - 2\mathrm{ER}^*}{\mathrm{ER}^*} + \ln\frac{1 - \mathrm{ER}^*}{\mathrm{ER}^*}.
$$

Bogacz et al. state the error-rate and decision-time relations at the optimum only as their Eqs. (55)–(56) and the optimal performance curve.

## Depends on

- [Choice probability and mean time in a diffusion decision](../../brain-and-cognitive-science/decisions/diffusion-choice-probability-and-mean-time.md)
- [Response time and nondecision time in the diffusion model](../../brain-and-cognitive-science/decisions/diffusion-model-response-time.md)

## Proof depends on

- [Choice probability and mean time in a diffusion decision](../../brain-and-cognitive-science/decisions/diffusion-choice-probability-and-mean-time.md)
- [Response time and nondecision time in the diffusion model](../../brain-and-cognitive-science/decisions/diffusion-model-response-time.md)

## Sources

- R. Bogacz, E. Brown, J. Moehlis, P. Holmes, and J. D. Cohen, "The physics of optimal decision making: a formal analysis of models of performance in two-alternative forced-choice tasks," *Psychological Review* 113(4) (2006), 700–765, "A Theory of Optimal Thresholds", Eqs. (42), (48)–(53). <https://doi.org/10.1037/0033-295X.113.4.700>
