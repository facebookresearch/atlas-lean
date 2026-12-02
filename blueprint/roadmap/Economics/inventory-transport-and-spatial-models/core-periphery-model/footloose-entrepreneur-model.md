# Footloose-entrepreneur model

The *footloose-entrepreneur (FE) model* has the same regions, sectors, preferences, iceberg cost $T > 1$ and endowments as [Krugman's core–periphery model](krugman-core-periphery-model.md), with $0 < \mu < 1 < \sigma$. The differences are as follows.

- **Technology.** A manufacturing firm producing $x$ has cost $wF + w_Urx$: a fixed requirement of skilled labor and a variable requirement of unskilled labor, whose wage is $w_U = 1$. So varieties are priced at $1$ locally and $T$ abroad.
- **Normalizations.** As in the core–periphery model, except that $L_U/L = (\sigma - \mu)/\mu$.
- **Instantaneous equilibrium.** For $\lambda \in [0, 1]$: numbers $Y_j$ and $G_j, w_j > 0$ with

    $$Y_1 = \frac{\mu\lambda w_1}{\sigma} + \frac{\sigma - \mu}{2\sigma}, \qquad Y_2 = \frac{\mu(1 - \lambda)w_2}{\sigma} + \frac{\sigma - \mu}{2\sigma},$$

    $$G_1^{1-\sigma} = \lambda + (1 - \lambda)\phi, \qquad G_2^{1-\sigma} = \lambda\phi + 1 - \lambda,$$

    $$w_1 = \frac{Y_1}{G_1^{1-\sigma}} + \phi\frac{Y_2}{G_2^{1-\sigma}}, \qquad w_2 = \phi\frac{Y_1}{G_1^{1-\sigma}} + \frac{Y_2}{G_2^{1-\sigma}},$$

    where $\phi = T^{1-\sigma} \in (0, 1)$.

- **Long run.** Real wages are $v_j = w_jG_j^{-\mu}$, with the same law of motion $\dot\lambda = \gamma\lambda(1 - \lambda)(v_1 - v_2)$. $\mathcal L_0^{FO}$ is the set of $\lambda$ at which an instantaneous equilibrium has $v_1 = v_2$.
- **Natural parameters and variables.** $x_{FE} = (\sigma - \mu)/(\sigma + \mu)$ and $\theta_{FE} = \mu/(\sigma - 1)$. For $\lambda \in (0, 1)$: $\eta = \lambda w_1/((1 - \lambda)w_2)$, $Y = Y_1/Y_2$, $\Delta = G_1^{1-\sigma}/G_2^{1-\sigma}$ and $q = v_1/v_2$.
- $\mathcal N_0^{FO}$ is the set of $\eta > 0$ at which the solution of the natural system (26) of [the natural state space](natural-state-space.md), with parameters $(\phi, x_{FE}, \theta_{FE})$, has $q = 1$.
- The FE no-black-hole condition is $\theta_{FE} < 1$.

## Depends on

- [Krugman's core–periphery model](krugman-core-periphery-model.md)
- [The natural state space of the core–periphery model](natural-state-space.md)

## Proof depends on

No page: a definition has no proof.

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 3, pp. 217–219: the cost function (29), the prices (30), the normalization of Section 3.1, the instantaneous equilibrium (31), the natural parameters (32) and $x = (\sigma - \mu)/(\sigma + \mu)$, the variable $q$ (33), and the sets (36). As on the core–periphery page, the equilibrium system (31) is taken as the definition. The source states the sets $\mathcal L_0^{FO}$ for $\lambda > 0$. Read in the published version.
