# Aggregate output in the dynamic economy

A discrete-time economy has $n$ sectors.

- *Technology.* Production takes one period:

    $$x_{i,t+1} = \Xi_{it}\,\zeta_i\,l_{it}^{1-\mu}\prod_j x_{ijt}^{\mu a_{ij}},$$

    with $\mu \in [0, 1)$ and an input-output matrix $A$ with unit row sums.

- *Shocks.* $\log\Xi_{it} = \varphi\log\Xi_{i,t-1} + \tilde\epsilon_{it}$, with $\varphi \in [0, 1]$ and $\tilde\epsilon_{it}$ independent across sectors and time, with mean $0$ and variance $1$. $\Xi_{it}$ is known when period-$t$ decisions are made.
- *Normalization.*

    $$\zeta_i = (1 - \rho\mu)^{-(1-\mu)}\prod_j(\rho\mu a_{ij})^{-\mu a_{ij}}.$$

- *Household.* A representative household supplies one unit of labor each period and maximizes $E_0\sum_t\rho^t\sum_i\beta_i\log c_{it}$, with $\rho \in (0, 1)$. It trades complete markets: shares in all sectors and $n$ risk-free bonds in zero net supply.

**Theorem.** In equilibrium, with $\tilde{\mathcal L} = (I - \rho\mu A)^{-1}$ and $v_i = \sum_j\beta_j\tilde\ell_{ji}$,

$$(1 - \rho\varphi)\sum_{t=0}^\infty\rho^t\log(\mathrm{GDP}_{t+1}) = \sum_{t=0}^\infty\rho^t\sum_{i=1}^nv_i\,\tilde\epsilon_{it} + K,$$

where $K$ is deterministic: it depends only on the parameters and on the initial state of the economy.
Moreover, $v_i = p_{it}x_{it}/\mathrm{GDP}_t$ is sector $i$'s Domar weight in every period.

## Depends on

- [Aggregate output as a Domar-weighted sum of shocks](aggregate-output-as-a-domar-weighted-sum-of-shocks.md)

## Proof depends on

None.

## Proof sketch

A proof must:

- solve the dynamic equilibrium. With logarithmic utility and Cobb–Douglas technologies, each sector spends constant shares of revenue on inputs, discounted by $\rho$. This yields log-linear laws of motion for log outputs,

    $$\log x_{t+1} = \epsilon_t + (1-\mu)\log l + \mu A\log x_t + \text{const},$$

    with the input shares $\rho\mu a_{ij}$ governing the steady-state Domar weights;

- compute $\log\mathrm{GDP}_{t+1}$ from the household's consumption index;
- sum with weights $\rho^t$, use the AR(1) structure to replace $\log\Xi_{it}$ by $\sum_{s\le t}\varphi^{t-s}\tilde\epsilon_{is}$, and collect terms. This produces the factor $1 - \rho\varphi$.

The proof must track the initial state, which enters only through $K$.

## Sources

- D. Acemoglu, A. Ozdaglar and A. Tahbaz-Salehi, "Microeconomic origins of macroeconomic tail risks", *American Economic Review* 107(1):54–108, 2017, <https://doi.org/10.1257/aer.20151086>: Section VII, equations (11)–(15), footnote 26 and Proposition 11, with its proof in Appendix A, Section O. Pages 81–83 and 100–102.
