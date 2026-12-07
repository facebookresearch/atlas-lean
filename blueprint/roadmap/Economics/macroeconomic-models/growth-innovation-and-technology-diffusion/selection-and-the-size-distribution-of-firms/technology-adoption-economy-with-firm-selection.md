# Technology adoption economy with firm selection

**Consumers** (Section II.A). Time is continuous. The population at time $t$ is $He^{\eta t}$ with $\eta \ge 0$, and each consumer supplies one unit of labor. A
representative consumer has preferences over per capita consumption $C_te^{-\eta t}$ of a composite good,

$$\Bigl(E\Bigl[\int_0^\infty\rho e^{-\rho t}[C_te^{-\eta t}]^{1-\gamma}dt\Bigr]\Bigr)^{1/(1-\gamma)},\qquad \rho, \gamma > 0 .$$

With $\beta \in (0, 1)$ and $M_t$ the measure of available commodities over types $u$ and prices $p$, the composite good and its price index are

$$C_t = \Bigl[\int u^{1-\beta}c_t^\beta(u, p)\,dM_t(u, p)\Bigr]^{1/\beta},\qquad P_t = \Bigl[\int up^{-\beta/(1-\beta)}dM_t(u, p)\Bigr]^{-(1-\beta)/\beta} .$$

Along a balanced growth path per capita consumption and real wages grow at a rate $\kappa$, and the interest rate is $r = \rho + \gamma\kappa$.

- **Assumption 1.** $\eta \ge 0$ and $\rho + \gamma\kappa > \kappa + \eta$.

**Firms** (Section II.B).

- *Revenues.* A firm of age $a$ set up at $t$ uses labor $L_{t,a}$, and its revenue in units of the composite good is $R_{t,a} = C_{t+a}^{1-\beta}(Z_{t,a}L_{t,a})^\beta$.
- *Productivity.* $Z_{t,a} = Z\exp(\theta_Et + \theta_Ia + \sigma_ZW_{t,a})$, with $W_{t,a}$ independent standard Brownian motions across firms and $Z$ the initial
    productivity. Along the balanced growth path $\kappa = \theta_E + \frac{1 - \beta}{\beta}\eta$, the source's equation (6).

- *Fixed costs and exit.* An existing firm continues only by paying $\lambda_F$ units of labor per unit of time, and exit is irreversible.
- *Size.* Optimal variable labor makes revenues net of fixed and variable costs equal to $w_{t+a}\lambda_F(e^{s_a} - 1)$, where log size relative to fixed costs
    follows $ds_a = \mu\,da + \sigma\,dW_{t,a}$ with

    $$\mu = \frac{\beta}{1 - \beta}(\theta_I - \theta_E),\qquad \sigma = \frac{\beta}{1 - \beta}\sigma_Z,$$

    and starts at $S[Z]$, defined in terms of the de-trended consumption $C$ and wage $w$ by

    $$e^{S[Z]} = \frac{1 - \beta}{\lambda_F}\cdot\frac{C}{w}\Bigl(\frac{\beta Z}{w}\Bigr)^{\beta/(1-\beta)} .$$

- *Value.* The value of a firm of size $s$ relative to its fixed costs is

    $$V(s) = \max_\tau E\Bigl[\int_0^\tau e^{-(r-\kappa)a}(e^{s_a} - 1)\,da \Bigm| s_0 = s\Bigr] .$$

- **Assumption 2.** $\rho + \gamma\kappa > \kappa + \mu + \tfrac12\sigma^2$.

**Entry.** Entry at a rate of $l$ firms per unit of time costs $\lambda_El$ units of labor per unit of time, and an entrant draws $Z$ from a distribution $J$.
Along the balanced growth path entry takes place at all times, and expected profits from entry are zero,

$$\lambda_E = \lambda_F\int V(S[Z])\,dJ(Z) .$$

- **Assumption 3.** $\int Z^{\beta/(1-\beta)}dJ(Z) < \infty$.

The source derives the value function $V$ and the exit barrier, its equations (11)–(12), from the Bellman equation with the boundary conditions it
states; those, its demand and price relations (2) and (7), and its interpretation of the variables are not stated here.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. G. J. Luttmer, "Selection, growth, and the size distribution of firms", *Quarterly Journal of Economics* 122(3):1103–1144, 2007, <https://doi.org/10.1162/qjec.122.3.1103>, Section II, equations (1), (3)–(6), (8)–(10) and (13), and Assumptions 1–3 (printed pp.1110–1115).
