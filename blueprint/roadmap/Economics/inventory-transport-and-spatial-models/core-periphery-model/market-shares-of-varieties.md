# Market shares of individual varieties

In [Krugman's core–periphery model](krugman-core-periphery-model.md), at an instantaneous equilibrium with $\lambda \in [0, 1]$, the consumer price in market $j$ of a variety produced in region $k$ is $w_k$ if $j = k$ and $Tw_k$ if $j \ne k$, and under the CES demand of the model its share of market $j$'s spending on manufactures is $(\text{price}/G_j)^{1-\sigma}$. Write $s_{j|k}$ for the share in market $j$ of one variety produced in region $k$, and $\phi = T^{1-\sigma}$:

$$s_{1|1} = \frac{w_1^{1-\sigma}}{G_1^{1-\sigma}}, \quad s_{1|2} = \frac{\phi w_2^{1-\sigma}}{G_1^{1-\sigma}}, \quad s_{2|1} = \frac{\phi w_1^{1-\sigma}}{G_2^{1-\sigma}}, \quad s_{2|2} = \frac{w_2^{1-\sigma}}{G_2^{1-\sigma}}.$$

**Theorem (derived).** At every instantaneous equilibrium:

1. $\lambda s_{1|1} + (1 - \lambda)s_{1|2} = 1$ and $\lambda s_{2|1} + (1 - \lambda)s_{2|2} = 1$: the $\lambda$ varieties from region 1 and the $1 - \lambda$ from region 2 exhaust each market.
2. $s_{1|1}/s_{1|2} = s_{2|1}/s_{2|2} = (w_1/w_2)^{1-\sigma}/\phi$.

**Proof.** (1) The price-index equations say

$$G_1^{1-\sigma} = \lambda w_1^{1-\sigma} + (1 - \lambda)\phi w_2^{1-\sigma}$$

and

$$G_2^{1-\sigma} = \lambda\phi w_1^{1-\sigma} + (1 - \lambda)w_2^{1-\sigma};$$

divide by $G_j^{1-\sigma}$. (2) Divide the definitions.

## Depends on

- [Krugman's core–periphery model](krugman-core-periphery-model.md)

## Proof depends on

No page: the proof divides the price-index equations, as shown above.

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 2.7.3, (22), p. 214 ("I am following the notational convention $s_{\mathrm{fromto}}$"; "By definition of $G_j$ in (11), it is clear that $\lambda s_{11} + (1 - \lambda)s_{12} \equiv 1$"), demand (3) and pricing (5), p. 209. **Disclosure:** the published page writes $s_{21} = \phi w_1^{1-\sigma}/G_2^{1-\sigma}$, which is the share in market 2 of a region-1 variety. This page writes every share as $s_{j|k}$ (market $j$, origin $k$) so that one convention covers all four, and states the source's identity in that notation. The source's comparative remark that $s_{11}$ "increases relative to" $s_{12}$ as $\lambda$ rises is not stated. By part 2 it amounts to $w_1/w_2$ decreasing in $\lambda$, which these pages do not establish. Read in the published version.
