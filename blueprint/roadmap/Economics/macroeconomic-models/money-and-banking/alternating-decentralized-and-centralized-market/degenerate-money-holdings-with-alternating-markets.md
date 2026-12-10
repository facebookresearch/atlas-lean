# Degenerate money holdings with alternating markets

In the setting of [bargaining with a linear value of money](bargaining-with-a-linear-value-of-money.md), with a constant money supply $M$, let $\alpha\sigma \in (0, 1/2]$ be the probability that an agent is a
buyer, and also that it is a seller, in a single-coincidence day meeting. Suppose that $c(q) = q$, that $u$ is three times differentiable, and that $u'$ is log-concave,
$u'u''' \le (u'')^2$. Consider a monetary equilibrium in the source's sense, with night hours interior, and exclude the case $\phi_t = \beta\phi_{t+1}$ with $\theta = 1$.

Then for every $t$:

1. every agent leaves the centralized market at $t$ with the same money holding $m_{t+1} = M$, so the distribution of money entering the day market at $t + 1$ is
    degenerate at $M$;
2. in single-coincidence meetings the buyer spends all of $M$, and the day quantities $q_t$ satisfy the source's equation (18),

    $$z(q_t) = \beta z(q_{t+1})\Bigl[\alpha\sigma\frac{u'(q_{t+1})}{z'(q_{t+1})} + 1 - \alpha\sigma\Bigr],\qquad q_t \in (0, q^*) .$$

*Planned proof.* The source argues by the following steps; the steps it does not derive are marked, and the proof remains to be written.

- *Reduction.* By repeated substitution, the choice of $m_{t+1}$ maximizes $-\phi_tm_{t+1} + \beta[v_{t+1}(m_{t+1}) + \phi_{t+1}m_{t+1}]$, with the source's $v_{t+1}$ of its equation (13), whose derivative is its (15).
- *No hoarding.* The left slope of this objective at $m^*_{t+1}$ is proportional to $-\phi_t + \beta\phi_{t+1} + \beta\alpha\sigma\phi_{t+1}S$ with the source's $S \le 0$ of (16), strictly negative outside the excluded case, so
    every maximizer is below $m^*_{t+1}$.

- *Strict concavity.* $v_{t+1}$ is strictly concave on $[0, m^*_{t+1})$. The source states that with $c(q) = q$ the second derivative has the sign of $G + (1 - \theta)[u'u''' - (u'')^2]$ for some
    $G < 0$, which it does not derive; with log-concave $u'$ both terms are nonpositive and $G < 0$.

- *Conclusion.* The maximizer is then unique and common to all agents, money-market clearing gives $m_{t+1} = M$, and the first-order condition at $M$ with $\phi_tM = z(q_t)$ and
    the bargaining solution's $q'_t(M) = \phi_t/z'(q_t)$ gives (18).

The source states this characterization in its Section III for preferences satisfying these conditions, or for $\theta$ near $1$ without a threshold, which is not stated
here. Its equilibrium definition and the interior-hours conditions are as in its Section III; the existence and uniqueness of a stationary value
function, which it refers to a working paper, are not used.

## Depends on

- [Bargaining with a linear value of money](bargaining-with-a-linear-value-of-money.md)

## Proof depends on

None.

## Sources

- R. Lagos and R. Wright, "A unified framework for monetary theory and policy analysis", *Journal of Political Economy* 113(3):463–484, 2005, <https://doi.org/10.1086/429804>, Section III, the definition of equilibrium, equations (12)–(18) and footnote 7 (pp.468–472).
