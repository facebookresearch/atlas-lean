# Grossman-Miller equilibrium number of market makers

In the CARA-normal market for immediacy, the price concession paid by a liquidity trader shrinks as more market makers share the order, and free entry at a fixed participation cost determines a unique equilibrium number of market makers.

**Setting.** This is the immediacy stage of the Grossman-Miller model. A liquidity trader arrives holding an imbalance $i\sim N(0,\sigma_i^2)$, $\sigma_i>0$, and $M\ge1$ market makers hold nothing. All $M+1$ agents have CARA utility with risk aversion $a>0$. The asset is next valued at $\mu+\varepsilon$ with $\varepsilon\sim N(0,\sigma^2)$, $\sigma>0$, independent of $i$, and the current price $p$ clears the market. Each market maker pays a participation cost $c>0$ before $i$ is known.

**Theorem (Grossman and Miller 1988).** Given $i$, each agent ends with $i/(M+1)$ units and

$$
p=\mu-\frac{a\sigma^2\,i}{M+1},
$$

so the price concession $|\mu-p|$ is strictly decreasing in $M$ when $i\ne0$ and is zero for all $M$ when $i=0$. A market maker's ex ante certainty-equivalent gain from participating is

$$
g(M)=\frac{1}{2a}\ln\Big(1+\frac{a^2\sigma^2\sigma_i^2}{(M+1)^2}\Big),
$$

strictly decreasing in $M$ with $g(M)\to0$. If $c\le g(1)$, the free-entry number $M^\ast$, defined by $g(M^\ast)\ge c>g(M^\ast+1)$, is unique and equals

$$
M^\ast=\Big\lfloor\frac{a\sigma\sigma_i}{\sqrt{e^{2ac}-1}}\Big\rfloor-1 .
$$

**Proof idea.** CARA-normal demands are $(\mu-p)/(a\sigma^2)$ for market makers; clearing with the trader gives $p$. Given $i$ the gain is $a\sigma^2 i^2/(2(M+1)^2)$, and the Gaussian integral over $i$ yields $g$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [S. J. Grossman and M. H. Miller, Liquidity and market structure, Journal of Finance 43 (1988), 617-633](https://doi.org/10.1111/j.1540-6261.1988.tb04594.x)
