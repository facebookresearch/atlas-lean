# Krugman home market effect

With CES differentiated goods, increasing returns and positive transport costs, the country with the larger market hosts a more than proportional share of the differentiated industry and is a net exporter of differentiated goods.

**Setting.** Two countries have labor $L_1,L_2>0$ and spending share $s=L_1/(L_1+L_2)$. Each produces a homogeneous good one-for-one from labor, traded freely and produced in both countries, so wages are equal and normalized to one. Consumers spend a fixed share $\mu\in(0,1)$ of income on a differentiated industry with CES elasticity $\sigma>1$; each variety needs a fixed labor input $f>0$ and constant marginal labor input. Differentiated goods face symmetric [iceberg trade costs](iceberg-trade-cost-matrix.md) $d_{12}=d_{21}=\tau>1$, and free entry gives zero profits. Let $\phi=\tau^{1-\sigma}\in(0,1)$ and let $\lambda$ be country $1$'s share of differentiated firms.

**Theorem (Krugman 1980).** In an equilibrium with firms in both countries ($0<\lambda<1$),

$$
\lambda=\frac12+\frac{1+\phi}{1-\phi}\Big(s-\frac12\Big).
$$

Within the equal-wage regime, an equilibrium with both sectors active in both countries requires $0<\lambda<1$, $\mu\lambda<s$, and $\mu(1-\lambda)<1-s$, where $\lambda$ is the displayed candidate. These inequalities are sufficient in the continuous-variety model: the differentiated industry uses labor shares $\mu\lambda$ and $\mu(1-\lambda)$, and each country allocates its remaining labor to the homogeneous good. Hence if $s>\frac12$ then $\lambda>s$: the larger country has a more than proportional share of firms and, since all firms have the same output value, it is a net exporter of differentiated goods.

**Proof idea.** Zero profit requires equal sales per firm in both locations. With $A=\lambda+\phi(1-\lambda)$ and $B=\phi\lambda+1-\lambda$, equal sales give $s/A+\phi(1-s)/B=\phi s/A+(1-s)/B$, so $sB=(1-s)A$, which solves to $\lambda=\frac{(1+\phi)s-\phi}{1-\phi}$.

## Depends on

- [Iceberg trade costs between locations](iceberg-trade-cost-matrix.md)

## Proof depends on

None.

## Sources

- [Krugman (1980), Scale economies, product differentiation, and the pattern of trade, American Economic Review](https://www.aeaweb.org/aer/top20/70.5.950-959.pdf)
