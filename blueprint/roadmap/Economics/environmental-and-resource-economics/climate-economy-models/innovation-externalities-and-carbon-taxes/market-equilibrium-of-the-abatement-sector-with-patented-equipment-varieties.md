# Market equilibrium of the abatement sector with patented equipment varieties

Work in the [abatement sector with endogenous innovation](abatement-innovation-model.md). At time $t$ an emission price $\tau_t > 0$ applies. The abatement producer chooses the flow input $Z_t > 0$ and quantities $x_{t,i} > 0$ of the equipment varieties $i \in [0, H_t]$ to maximize

$$
\tau_t A_t - Z_t - \int_0^{H_t} p_{t,i}\, x_{t,i}\, di, \qquad A_t = B Z_t^\alpha\Big(\int_0^{H_t} x_{t,i}^\beta\, di\Big)^\gamma,
$$

where $p_{t,i}$ is the price of variety $i$. Each variety is produced at unit cost by the holder of a one-period patent, who sets its price as a monopolist facing the producer's demand and takes the aggregates $A_t$ and $\int_0^{H_t} x_{t,k}^\beta\, dk$ as given. Innovators $j$ are competitive. Taking the patent value $\pi_t$, aggregate research $R_t$ and $H_{t-1}$ as given, each chooses research effort $r_{t,j}$ at unit cost and produces $h_{t,j} = r_{t,j}(H_{t-1}/R_t)^{1-\psi}$ new varieties. Since patents last one period, the varieties available at $t$ are those invented at $t$, so $H_t = \int h_{t,j}\, dj$ and $R_t = \int r_{t,j}\, dj$.

**Theorem.** Suppose an equilibrium has interior first-order conditions for the abatement producer, each monopolist and each innovator, with all varieties priced equally and used in equal amounts $x_{t,i} = X_t/H_t$, and positive research. Then:

1. $Z_t = \alpha\tau_t A_t$, and the producer's demand for variety $i$ is

    $$
    x_{t,i} = \big[\gamma\beta\tau_t A_t/\big(p_{t,i}\int_0^{H_t} x_{t,k}^\beta\, dk\big)\big]^{1/(1-\beta)};
    $$

2. every monopolist sets $p_{t,i} = 1/\beta$;
3. $X_t = \beta^2\gamma\tau_t A_t$, and the value of all patents is $\pi_t H_t = (1-\beta)\beta\gamma\tau_t A_t$;
4. $\pi_t H_t = R_t$, so $R_t = (1-\beta)\beta\gamma\tau_t A_t$, and $H_t = R_t^\psi H_{t-1}^{1-\psi}$.

**Proof.** *Part 1.* $\partial A_t/\partial Z_t = \alpha A_t/Z_t$, so the condition $\tau_t\,\alpha A_t/Z_t = 1$ gives $Z_t = \alpha\tau_t A_t$. The derivative of $A_t$ with respect to $x_{t,i}$ in the integral is $\gamma A_t\, \beta x_{t,i}^{\beta - 1}/\int x_{t,k}^\beta\, dk$. Equating $\tau_t$ times it to $p_{t,i}$ and solving for $x_{t,i}$ gives the demand.

*Part 2.* With the aggregates fixed, demand is $x = K p^{-1/(1-\beta)}$ for a constant $K > 0$, and profit is $K p^{-1/(1-\beta)}(p - 1)$. Its derivative in $p$ is $K p^{-1/(1-\beta)}\big[1 - (p - 1)/((1-\beta)p)\big]$, which vanishes exactly when $(1-\beta)p = p - 1$, that is $p = 1/\beta$.

*Part 3.* The first-order condition for $x_{t,i}$ reads

$$
p_{t,i}x_{t,i} = \gamma\beta\tau_t A_t\, x_{t,i}^\beta/\int x_{t,k}^\beta\, dk.
$$

Integrating over $i$ gives $\int p_{t,i}x_{t,i}\, di = \beta\gamma\tau_t A_t$. With $p_{t,i} = 1/\beta$ and $\int x_{t,i}\, di = X_t$, this gives $X_t = \beta^2\gamma\tau_t A_t$. Each patent earns $\pi_t = (X_t/H_t)(1/\beta - 1)$, so $\pi_t H_t = X_t(1-\beta)/\beta = (1-\beta)\beta\gamma\tau_t A_t$.

*Part 4.* An innovator's profit $\pi_t r(H_{t-1}/R_t)^{1-\psi} - r$ is linear in $r$. A positive interior choice therefore requires $\pi_t(H_{t-1}/R_t)^{1-\psi} = 1$, so $\pi_t h_{t,j} = r_{t,j}$ for each $j$. Integrating gives $\pi_t H_t = R_t$, and with part 3, $R_t = (1-\beta)\beta\gamma\tau_t A_t$. Also

$$
H_t = \int h_{t,j}\, dj = R_t(H_{t-1}/R_t)^{1-\psi} = R_t^\psi H_{t-1}^{1-\psi}.
$$

These are the source's equations (5)–(16). In the source, uniqueness of this equilibrium requires $\alpha + \beta\gamma + \psi\gamma(1-\beta) < 1$ (its footnote 13). That condition is not proved there and is not claimed here.

## Depends on

- [Abatement sector with endogenous innovation](abatement-innovation-model.md)

## Proof depends on

None beyond the page linked under Depends on.

## Sources

- R. Gerlagh, S. Kverndokk and K. E. Rosendahl, "Optimal timing of climate change policy: interaction between carbon taxes and innovation externalities", *Environmental and Resource Economics* 43(3):369–390, 2009, <https://doi.org/10.1007/s10640-009-9271-y>; published version: Sections 2.1–2.3 (equations (4)–(16)), printed pp. 375–377.
