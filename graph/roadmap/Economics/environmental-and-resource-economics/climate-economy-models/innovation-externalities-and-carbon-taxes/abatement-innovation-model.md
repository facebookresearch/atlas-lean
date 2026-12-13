# Abatement sector with endogenous innovation

In the model of Gerlagh, Kverndokk and Rosendahl, time is discrete, $t = 1, 2, \dots$. Emissions are $E_t = Y_t - A_t$, benchmark emissions minus abatement, and the pollution stock follows $S_t = (1 - \varepsilon) S_{t-1} + E_t$ with $0 < \varepsilon < 1$. Abatement is produced from a flow input $Z_t$ and equipment varieties $x_{t,i}$, $i \in [0, H_t]$:

$$
A_t = B Z_t^\alpha \Big(\int_0^{H_t} x_{t,i}^\beta\, di\Big)^\gamma, \qquad B > 0,\ 0 < \alpha, \beta, \gamma < 1,\ \alpha + \beta\gamma \le 1.
$$

With $X_t$ the aggregate equipment input used equally across varieties, $A_t = B Z_t^\alpha X_t^{\beta\gamma} H_t^{(1-\beta)\gamma}$. Knowledge accumulates by $H_t = R_t^\psi H_{t-1}^{1-\psi}$, $0 < \psi < 1$, where $R_t$ is aggregate research effort; an individual innovator with effort $r$ produces $r (H_{t-1}/R_t)^{1-\psi}$ new varieties. Inputs $Z$, equipment and research effort have unit cost.

*Market.* Facing an emission price $\tau_t$, the abatement producer maximizes $\tau_t A_t - Z_t - \int_0^{H_t} p_{t,i} x_{t,i}\, di$; each variety is supplied by a one-period patent holder acting as a monopolist; innovators are competitive and sell patents at their value. The resulting equilibrium satisfies $Z_t = \alpha \tau_t A_t$, equipment price $p = 1/\beta$, $X_t = \beta^2 \gamma \tau_t A_t$ and $R_t = (1 - \beta)\beta\gamma \tau_t A_t$.

*First best.* A planner with discount factor $\delta \in (0, 1)$ and damage function $D$, $D' > 0$, $D'' > 0$, minimizes $\sum_{t \ge 1} \delta^{t-1}\big[Z_t + R_t + X_t + D(S_t)\big]$ subject to the abatement technology, knowledge accumulation and stock dynamics. With $\theta_t$ the shadow price of emissions (the *Pigouvian tax*) and $\eta_t$ that of knowledge, the first-order conditions are

$$
Z_t = \alpha \theta_t A_t, \quad X_t = \beta\gamma \theta_t A_t, \quad R_t = \psi \eta_t H_t, \quad \eta_t H_t = \delta(1-\psi) \eta_{t+1} H_{t+1} + (1-\beta)\gamma \theta_t A_t, \quad \theta_t = D'(S_t) + \delta(1-\varepsilon)\theta_{t+1}.
$$

The abatement sector is *maturing* if the expenditure growth factor $\varphi_t = \tau_{t+1} A_{t+1}/(\tau_t A_t)$ is non-increasing in $t$.

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Gerlagh, S. Kverndokk and K. E. Rosendahl, "Optimal timing of climate change policy: interaction between carbon taxes and innovation externalities", *Environmental and Resource Economics* 43(3):369–390, 2009, <https://doi.org/10.1007/s10640-009-9271-y>; published version: Section 2 (equations (1)–(16)), Section 3.1 (equations (17)–(23)) and the definition of a maturing sector.
