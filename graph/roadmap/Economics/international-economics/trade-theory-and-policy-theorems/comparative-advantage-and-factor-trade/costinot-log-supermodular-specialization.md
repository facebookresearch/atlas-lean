# Costinot log-supermodularity theory of comparative advantage

If productivity is strictly log-supermodular in a country characteristic and a good characteristic, then in no competitive free-trade equilibrium does a country with a higher characteristic produce a good with a lower characteristic than a good produced by a country with a lower characteristic.

**Setting.** Countries are indexed by a characteristic $\gamma\in\Gamma\subseteq\mathbb{R}$ and goods by a characteristic $\sigma\in\Sigma\subseteq\mathbb{R}$. Labor is the only factor; one worker in country $\gamma$ produces $A(\sigma,\gamma)>0$ units of good $\sigma$. Markets are perfectly competitive and trade is free and costless, so in a [free-trade equilibrium](autarky-and-free-trade-equilibria.md) with goods prices $p(\sigma)>0$ and wages $w(\gamma)>0$, profit maximization requires

$$
p(\sigma)\,A(\sigma,\gamma)\le w(\gamma)\quad\text{for all}\ \sigma,\gamma,
$$

with equality whenever country $\gamma$ produces good $\sigma$. The productivity $A$ is strictly log-supermodular: for $\sigma'>\sigma$ and $\gamma'>\gamma$,

$$
A(\sigma',\gamma')\,A(\sigma,\gamma)>A(\sigma,\gamma')\,A(\sigma',\gamma).
$$

**Theorem (Costinot 2009).** In any competitive free-trade equilibrium, if country $\gamma$ produces good $\sigma$, country $\gamma'$ produces good $\sigma'$ and $\gamma'>\gamma$, then $\sigma'\ge\sigma$.

**Proof.** The profit conditions give $p(\sigma')A(\sigma',\gamma)\le p(\sigma)A(\sigma,\gamma)$ and $p(\sigma)A(\sigma,\gamma')\le p(\sigma')A(\sigma',\gamma')$. Multiplying and cancelling the positive prices yields $A(\sigma',\gamma)A(\sigma,\gamma')\le A(\sigma,\gamma)A(\sigma',\gamma')$, which contradicts strict log-supermodularity if $\sigma'<\sigma$.

**Remark.** Costinot's general version allows many factors with heterogeneous characteristics. From log-supermodularity of factor productivities and endowments, and under further assumptions, it derives how comparative advantage shapes the pattern of output across countries. The assignment of countries above need not carry over: factors are sorted across goods, but countries that share factor types can produce the same goods.

## Depends on

- [Autarky and free-trade competitive equilibria of a trading economy](autarky-and-free-trade-equilibria.md)

## Proof depends on

None.

## Sources

- [Costinot (2009), An elementary theory of comparative advantage (working-paper version of the Econometrica article)](https://doi.org/10.3386/w14645); abstract, for the general version
