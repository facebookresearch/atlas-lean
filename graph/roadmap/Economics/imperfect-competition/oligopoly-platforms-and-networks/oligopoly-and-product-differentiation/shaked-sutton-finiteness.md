# Shaked-Sutton finiteness property

Shaked and Sutton show that when quality improvements fall mainly on fixed rather than unit costs, vertically differentiated markets are natural oligopolies: only a bounded number of firms can hold positive market share however large the market grows.

**Setting.** There are $S$ consumers, $S\ge 1$, with incomes $y$ uniformly distributed on $[\underline y,\bar y]$ with $0<\underline y<\bar y$. A consumer buys at most one unit; buying quality $u$ at price $p$ yields $u\,(y-p)$, and not buying yields $u_0\,y$ for a baseline $u_0>0$. Firm $k$ offers quality $u_k\in[\underline u,\bar u]$ with $u_0<\underline u$, at unit variable cost $c(u_k)$ with $c$ continuous and $c(u)<\underline y$, plus a fixed cost depending on quality. Prices are chosen after qualities, with $p_k\ge c(u_k)$.

**Theorem (Shaked and Sutton 1983).** Suppose unit variable cost rises slowly enough that, for every income $y\in[\underline y,\bar y]$,

$$
u\mapsto u\,\big(y-c(u)\big)\ \text{is strictly increasing on }[\underline u,\bar u].
$$

Then there is an integer $N$, depending on $\underline y$, $\bar y$, $u_0$ and $c$ but not on $S$ or on fixed costs, such that in the distinct-quality price game, at most $N$ quality tiers have positive market share. For configurations with coincident qualities, do not count individual firms that merely split demand at the same cost price. An entry corollary counting firms requires a strictly positive avoidable fixed cost and the corresponding hypotheses of the source.

## Expansion

- Under the hypothesis, at prices equal to unit costs all consumers rank qualities identically, so market shares are ordered intervals of incomes.
- In any price equilibrium the top firm's price exceeds unit cost by an amount bounded below in terms of the income spread; iterate down the quality ladder.
- Each successive firm needs a lower income band, and the margins required for positive share shrink geometrically, so the ladder stops after finitely many steps depending only on preferences and $c$.
- Market size scales all profits by $S$ and so does not affect price equilibria.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Shaked and Sutton (1983), Natural Oligopolies, Econometrica 51](https://doi.org/10.2307/1912285)
