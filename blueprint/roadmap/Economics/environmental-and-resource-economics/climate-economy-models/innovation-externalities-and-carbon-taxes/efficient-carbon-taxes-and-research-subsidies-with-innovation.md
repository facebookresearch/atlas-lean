# Efficient carbon taxes and research subsidies with innovation externalities

Consider the [abatement sector with endogenous innovation](abatement-innovation-model.md), and a path satisfying the planner's first-order conditions there, with positive abatement.

**Theorem.**

1. *First best.* An emission tax equal to the Pigouvian tax, $\tau_t = \theta_t$, a subsidy at rate $s_x = 1 - \beta$ on abatement equipment, and a subsidy (or, if negative, a tax) on research effort at rate

    $$
    s_{r,t} = 1 - \frac{(1 - \beta)\gamma\, \theta_t A_t}{\psi\, \eta_t H_t}
    $$

    implement the first-best outcome in the market economy. If the abatement sector is maturing, $s_{r,t}$ is non-increasing over time.

2. *Second best.* If the emission price is the only instrument, so that the planner minimizes the same cost subject also to the market equilibrium conditions $Z_t = \alpha\tau_t A_t$, $X_t = \beta^2\gamma\tau_t A_t$ and $R_t = (1-\beta)\beta\gamma\tau_t A_t$, then the efficient carbon price exceeds the Pigouvian tax:

    $$
    \frac{\theta_t}{\tau_t} = 1 - \frac{\psi}{\alpha + \beta\gamma} \cdot \frac{\eta_t H_t}{\tau_t A_t} < 1.
    $$

    If the abatement sector is maturing, $\theta_t/\tau_t$ is non-decreasing over time, so the relative gap between the efficient price and the Pigouvian tax narrows.

The strict inequality in part 2 and both monotonicity statements assume the transversality condition

$$
[\delta(1-\psi)]^n \varphi_t\varphi_{t+1}\cdots\varphi_{t+n-1}\, x_{t+n} \to 0
$$

as $n \to \infty$, where $x_t = \eta_t H_t/(\tau_t A_t)$.

In the first best, where $\tau_t = \theta_t$, the knowledge condition

$$
\eta_t H_t = \delta(1-\psi)\eta_{t+1}H_{t+1} + (1-\beta)\gamma\,\theta_t A_t
$$

reads $x_t = (1-\beta)\gamma + \delta(1-\psi)\varphi_t x_{t+1}$. Iterating it and using the transversality condition gives

$$
x_t = (1 - \beta)\gamma\big\{1 + \delta(1-\psi)\varphi_t + [\delta(1-\psi)]^2 \varphi_t \varphi_{t+1} + \cdots\big\},
$$

each term of which is non-increasing in $t$ when $\varphi_t$ is non-increasing. In the second best the knowledge condition is the same, while $\theta_t = \tau_t(1 - c\,x_t)$ with $c = \psi/(\alpha + \beta\gamma)$. Substituting gives

$$
x_t\,[1 + (1-\beta)\gamma c] = (1-\beta)\gamma + \delta(1-\psi)\varphi_t\, x_{t+1},
$$

and the same iteration shows that $x_t$, and hence $c\,x_t = 1 - \theta_t/\tau_t$, is non-increasing.

## Depends on

- [Abatement sector with endogenous innovation](abatement-innovation-model.md)

## Proof depends on

None.

## Sources

- R. Gerlagh, S. Kverndokk and K. E. Rosendahl, "Optimal timing of climate change policy: interaction between carbon taxes and innovation externalities", *Environmental and Resource Economics* 43(3):369–390, 2009, <https://doi.org/10.1007/s10640-009-9271-y>; published version: Section 3.1 (equations (24)–(30), Proposition 1 and proof) and Section 3.2 (equations (31)–(39), Proposition 2 and proof).
