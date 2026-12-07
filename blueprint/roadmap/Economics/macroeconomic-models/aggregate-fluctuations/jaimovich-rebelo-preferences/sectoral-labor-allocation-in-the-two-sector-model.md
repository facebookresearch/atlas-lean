# Sectoral labor allocation in the two-sector model

Consider the source's two-sector economy: preferences are the [Jaimovich–Rebelo utility](jaimovich-rebelo-utility.md), consumption and investment are produced in separate sectors,

$$C_t = A_tz^c_t(u^c_tK^c_t)^{1-\alpha}(N^c_t)^\alpha,\qquad I^c_t + I^i_t = A_tz^i_t(u^i_tK^i_t)^{1-\alpha}(N^i_t)^\alpha,$$

with $\alpha \in (0, 1)$, each sector's capital accumulating with its own investment and utilization as in the one-sector model, and $N^c_t + N^i_t = N_t$. Consider an interior
allocation at date $t$ at which labor is allocated optimally between the representative household's hours and consumption-sector hours, holding the
other date-$t$ choices fixed.

1. *GHH case* ($\gamma = 0$, with $X_{-1} = 1$). Then $\theta\psi N_t^{\theta-1} = \alpha C_t/N^c_t$.
2. *KPR case* ($\gamma = 1$). Then, with $\psi N_t^\theta < 1$,

    $$\frac{\theta\psi N_t^{\theta-1}}{1 - \psi N_t^\theta} = \frac{\alpha}{N^c_t} .$$

    Consequently, across two such allocations, $N^c_t$ and $N^i_t$ cannot both be strictly larger at the second.

*Proof.*

- *First-order condition.* A unit of consumption-sector labor raises $C_t$ by $\alpha C_t/N^c_t$, so optimality equates the marginal rate of substitution of hours for consumption with
    $\alpha C_t/N^c_t$.

- *Part 1.* With $X_t = 1$, the period utility depends on $C_t - \psi N_t^\theta$, and the marginal rate of substitution is $\theta\psi N_t^{\theta-1}$.
- *Part 2.* With $X_t = C_t$, the period utility depends on $C_t(1 - \psi N_t^\theta)$, and the marginal rate of substitution is $C_t\theta\psi N_t^{\theta-1}/(1 - \psi N_t^\theta)$; dividing by $C_t$ gives the
    relation. Its left side is strictly increasing in $N_t$ and its right side strictly decreasing in $N^c_t$, so a larger $N^c_t$ requires a smaller $N_t$, hence a smaller $N^i_t$. $\square$

The source states these conditions in its Section III, following Christiano and Fitzgerald, to show that sectoral comovement of hours is impossible with
KPR preferences and possible with GHH preferences; this page derives the KPR relation directly from the first-order conditions. The source's numerical
results for intermediate $\gamma$ are not stated here.

## Depends on

- [Jaimovich–Rebelo utility](jaimovich-rebelo-utility.md)
- [KPR and GHH preferences as special cases](nested-kpr-and-ghh-preferences.md)

## Proof depends on

None.

## Sources

- N. Jaimovich and S. Rebelo, "Can news about the future drive the business cycle?", *American Economic Review* 99(4):1097–1118, 2009, <https://doi.org/10.1257/aer.99.4.1097>, Section III, equations (17)–(22) and the paragraph after them (pp.1107–1108).
