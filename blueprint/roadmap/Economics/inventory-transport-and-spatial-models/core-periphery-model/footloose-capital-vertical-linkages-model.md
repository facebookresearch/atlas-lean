# Footloose-capital model with vertical linkages

The *footloose-capital vertical-linkages (FCVL) model* has two regions and the preferences (1) of [Krugman's core–periphery model](krugman-core-periphery-model.md), with $0 < \mu < 1 < \sigma$ and iceberg cost $T > 1$; write $\phi = T^{1-\sigma} \in (0, 1)$.

- **Factors.** One unit of mobile capital, a share $\lambda \in [0, 1]$ of it used in region 1; each unit is one firm. Capital ownership is split evenly between the regions. There are $L_U = \bigl((1 - \alpha)\sigma + \alpha - \mu\bigr)/\mu$ immobile unskilled workers, half in each region, with wage $1$.
- **Technology.** A firm's cost is $w + rw_U^{1-\alpha}G^\alpha x$, with $0 < \alpha < 1$ and $r = 1 - 1/\sigma$, where $w$ is the capital reward and $G$ the local manufacturing price index.
- **Instantaneous equilibrium.** For $\lambda \in [0, 1]$: positive numbers $D_j$ ($= G_j^{1-\sigma}$), $w_j$ and $E_j$ (spending on manufactures) with $\bar w = \lambda w_1 + (1 - \lambda)w_2$ and

    $$E_1 = \mu\frac{L_U + \bar w}{2} + \alpha(\sigma - 1)\lambda w_1, \qquad E_2 = \mu\frac{L_U + \bar w}{2} + \alpha(\sigma - 1)(1 - \lambda)w_2,$$

    $$D_1 = \lambda D_1^\alpha + \phi(1 - \lambda)D_2^\alpha, \qquad D_2 = \phi\lambda D_1^\alpha + (1 - \lambda)D_2^\alpha,$$

    $$\sigma w_1 = D_1^\alpha\Bigl(\frac{E_1}{D_1} + \phi\frac{E_2}{D_2}\Bigr), \qquad \sigma w_2 = D_2^\alpha\Bigl(\phi\frac{E_1}{D_1} + \frac{E_2}{D_2}\Bigr).$$

- **Law of motion.** Capital moves by $\dot\lambda = \gamma\lambda(1 - \lambda)(w_1 - w_2)$; an interior steady state is $\lambda \in (0, 1)$ with $w_1 = w_2$.
- **Natural variables and parameters.** For $\lambda \in (0, 1)$: $\eta = \lambda w_1/((1 - \lambda)w_2)$, $Y = E_1/E_2$, $\Delta = D_1/D_2$, $q = w_1/w_2$; $\theta_{VL} = \alpha$ and

    $$x_{VL} = \bigl(\sigma - \alpha(\sigma - 1)\bigr)/\bigl(\sigma + \alpha(\sigma - 1)\bigr).$$

## Depends on

- [Krugman's core–periphery model](krugman-core-periphery-model.md)

## Proof depends on

No page: a definition has no proof.

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Appendix 2.1, pp. 233–234: the cost function (59), the law of motion (60), the normalizations, the instantaneous-equilibrium system (61), and the natural variables and parameters (62)–(63). As on the core–periphery page, the system (61) is taken as the definition. Read in the published version.
