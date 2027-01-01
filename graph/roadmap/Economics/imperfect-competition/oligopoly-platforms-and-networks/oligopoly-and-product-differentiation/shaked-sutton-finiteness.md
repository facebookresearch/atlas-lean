# Shaked-Sutton finiteness property

Shaked and Sutton show that when quality improvements fall mainly on fixed rather than unit costs, vertically differentiated markets are natural oligopolies: only a bounded number of firms can hold positive market share however large the market grows.

**Setting.** There are $S$ consumers, $S\ge 1$, with incomes $y$ uniformly distributed on $[\underline y,\bar y]$ with $0<\underline y<\bar y$. A consumer buys at most one unit; buying quality $u$ at price $p$ yields $u\,(y-p)$, and not buying yields $u_0\,y$ for a baseline $u_0>0$. Firm $k$ offers quality $u_k\in[\underline u,\bar u]$ with $u_0<\underline u$, at unit variable cost $c(u_k)$ with $c$ continuous and $c(u)<\underline y$, plus a fixed cost depending on quality. Prices are chosen after qualities, with $p_k\ge c(u_k)$.

**Theorem (Shaked and Sutton 1983).** Suppose unit variable cost rises slowly enough that, for some $\eta>0$,

$$
u'\,\big(\underline y-c(u')\big)-u\,\big(\underline y-c(u)\big)\ge\eta\,(u'-u)\qquad\text{whenever }\underline u\le u<u'\le\bar u .
$$

For every income $y\in[\underline y,\bar y]$ the map $u\mapsto u\,\big(y-c(u)\big)$ then satisfies the same inequality, so it is strictly increasing on $[\underline u,\bar u]$. Then there is an integer $N$, depending on $\underline y$, $\bar y$ and $\eta$ but not on $S$ or on fixed costs, such that in every pure price equilibrium of the distinct-quality price game, at most $N$ quality tiers have positive market share. For configurations with coincident qualities, do not count individual firms that merely split demand at the same cost price. An entry corollary counting firms requires a strictly positive avoidable fixed cost and the corresponding hypotheses of the source.

That these maps are strictly increasing is not enough by itself. For $\underline y=\underline u=1$, $\bar y=\bar u=2$, $u_0=\frac14$ and the cost with $u\,(1-c(u))=\frac12+\frac{(u-1)^2}{8}$ they are, but for every $k\ge2$ the qualities $1,1+h,\dots,1+(k-1)h$ all have positive market share in a price equilibrium once $h>0$ is small.

## Expansion

- Under the hypothesis, at prices equal to unit costs all consumers rank qualities identically, preferring higher ones. So in equilibrium every tier above a selling one sells too, since at a price just above its cost it would win that tier's buyers. Richer consumers buy higher qualities, so market shares are ordered intervals of incomes.
- In any price equilibrium compare each tier with the next lower one and with not buying, and iterate down the quality ladder. The income spread alone gives no positive lower bound on the top margin: for two almost equal qualities at constant cost zero in a fully covered market it tends to zero with the quality gap.
- Each successive firm needs a lower income band, and these bands shrink geometrically. Let $u_1<\dots<u_k$ be the selling tiers and $p_1,\dots,p_k$ their prices. Let $t_i$ be the income, measured above $\underline y$, at which a consumer is indifferent between tiers $i$ and $i+1$, and put $t_k=\bar y-\underline y$. Then

    $$
    t_i+\eta\le\frac{u_{i+1}\,\big(p_{i+1}-c(u_{i+1})\big)}{u_{i+1}-u_i}\le t_{i+1}-t_i ,\qquad 1\le i<k,
    $$

    by the indifference condition with $p_i\ge c(u_i)$, and by the first-order condition for $p_{i+1}$. Hence $t_{i+1}\ge2t_i+\eta$, and $t_1\ge0$ gives $(2^{k-1}-1)\,\eta\le\bar y-\underline y$. So the ladder stops after finitely many steps, at most $N=1+\big\lfloor\log_2\big(1+(\bar y-\underline y)/\eta\big)\big\rfloor$.
- Market size scales operating profits, before the sunk fixed costs, by $S$ and so does not affect price equilibria.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Shaked and Sutton (1983), Natural Oligopolies, Econometrica 51](https://doi.org/10.2307/1912285)
