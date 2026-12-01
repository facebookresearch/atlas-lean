# Candidate adoption threshold when the pollutant does not decay

Consider [optimal timing of an irreversible emission reduction under uncertainty](optimal-timing-of-emission-reduction-under-uncertainty.md) with no natural decay of the pollutant, $\delta = 0$.

**Theorem.**

1. The function

    $$
    W^A(\theta, M) = -\frac{\theta M^2}{r - \alpha} - \frac{\sigma_2^2\theta}{(r - \alpha)^2}
    $$

    solves the Bellman equation of the adopt region. For constants $a$, $\gamma$ and $\eta$, the function

    $$
    W^N(\theta, M) = a\,\theta^\gamma e^{\eta M} - \frac{\theta M^2}{r - \alpha} - \frac{2\beta^2 E_0^2\theta}{(r - \alpha)^3} - \frac{2\beta E_0\theta M}{(r - \alpha)^2} - \frac{\sigma_2^2\theta}{(r - \alpha)^2}
    $$

    solves the Bellman equation of the no-adopt region if and only if $a = 0$ or

    $$
    r = \alpha\gamma + \tfrac12\sigma_1^2\gamma(\gamma - 1) + \tfrac12\sigma_2^2\eta^2 + \beta E_0\eta.
    $$

2. Fix $M \ge 0$ and put $\Omega = (r - \alpha)M + \beta E_0$, $A = \dfrac{\sigma_1^2\Omega^2 + \sigma_2^2 (r - \alpha)^2}{2\Omega^2}$ and $B = \alpha - \tfrac12\sigma_1^2 + \dfrac{(r - \alpha)\beta E_0}{\Omega}$. Suppose that $K > 0$, $\sigma_1^2\Omega^2 + \sigma_2^2(r-\alpha)^2 > 0$, $\beta E_0 > 0$ and

    $$
    \frac{\sigma_2^2 (r - \alpha)}{2\Omega^2} + \frac{\beta E_0}{\Omega} < 1.
    $$

    Let

    $$
    \gamma = \frac{-B + \sqrt{B^2 + 4Ar}}{2A}, \qquad \eta = \frac{(r - \alpha)\gamma}{\Omega}, \qquad \theta^\ast = \frac{\gamma (r - \alpha)^3 K}{2(\gamma - 1)\beta E_0\,\Omega}, \qquad a = \frac{2\beta E_0\,(\theta^\ast)^{1-\gamma} e^{-\eta M}}{(r - \alpha)^2\eta}.
    $$

    Then $\gamma > 1$ and $\theta^\ast > 0$; $(\gamma, \eta)$ satisfies the characteristic equation in part 1; and at $(\theta^\ast, M)$ the function $W^N$ built from these constants satisfies value matching, $W^N = W^A - K$, together with smooth pasting in $\theta$ and in $M$.

The source proposes adopting the policy as soon as $\theta \ge \theta^\ast(M)$. Because $\gamma$, $\eta$ and $a$ depend on $M$, the construction matches a different solution of the Bellman equation at each $M$, so it identifies a candidate threshold rather than proving that this rule is optimal; the source also only outlines its claim that $\theta^\ast$ decreases in $M$. The hypothesis displayed above is exactly $\gamma > 1$. It fails at $M = 0$ whenever $\sigma_2 > 0$, where it would give $\theta^\ast < 0$. The expression for $a$ is forced by smooth pasting in $M$, $a\eta(\theta^\ast)^\gamma e^{\eta M} = 2\beta E_0\theta^\ast/(r - \alpha)^2$; the source prints this condition and the formula for $a$ with a sign slip and with $\eta$ in the numerator. The source writes $\gamma$ in a factored form that equals the positive root only when $B > 0$.

## Depends on

- [Optimal timing of an irreversible emission reduction under uncertainty](optimal-timing-of-emission-reduction-under-uncertainty.md)

## Proof depends on

None.

## Sources

- R. S. Pindyck, "Optimal timing problems in environmental economics", *Journal of Economic Dynamics and Control* 26(9–10):1677–1697, 2002, <https://doi.org/10.1016/S0165-1889(01)00090-2>; published version on the author's website: Section 3.1, equations (38)–(47) and footnotes 10–11, read from page images.
