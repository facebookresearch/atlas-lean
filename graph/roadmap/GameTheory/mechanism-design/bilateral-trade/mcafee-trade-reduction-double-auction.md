# McAfee: the trade-reduction double auction

McAfee's double auction executes all efficient trades at a midpoint price when that price lies between the marginal bid and ask, and otherwise drops the least valuable efficient trade and charges the marginal prices; truthful reporting is a dominant strategy for every buyer and seller, and the auctioneer never loses money.

**Theorem (McAfee, 1992).** There are $m\ge1$ buyers and $n\ge1$ sellers of a homogeneous good. Buyer $i$ wants one unit and has private value $b_i$; seller $j$ owns one unit and has private cost $s_j$; values are drawn from a distribution $F$ and costs from a distribution $G$, both with bounded support in the relevant direction: there are real numbers $\underline b$ and $\overline s$ with $F(\underline b)=0$ and $G(\overline s)=1$ (for example, values and costs in a bounded interval). A buyer with value $b$ who buys at price $p$ gets $b-p$, a seller with cost $s$ who sells at price $p$ gets $p-s$, and an agent who does not trade and pays nothing gets $0$. Given the reports, let $b_{(1)}\ge\dots\ge b_{(m)}$ and $s_{(1)}\le\dots\le s_{(n)}$ be the order statistics, where tied agents are ordered uniformly at random, each tied agent being equally likely to occupy each of the tied positions. Set $b_{(m+1)}=\sup\{b:F(b)=0\}$, the lowest possible value, and $s_{(n+1)}=\inf\{s:G(s)=1\}$, the highest possible cost; both are finite real numbers by the support assumption, so $p_0$ below is always a real number. Let $k$ be the largest index $k\le\min\{m,n\}$ with $b_{(k)}\ge s_{(k)}$, and $k=0$ if $b_{(1)}<s_{(1)}$; this is the efficient number of trades, characterized by $b_{(k)}\ge s_{(k)}$ and $b_{(k+1)}<s_{(k+1)}$ when $k<\min\{m,n\}$, and trade is executed when it produces exactly zero surplus. Let $p_0=\tfrac12(b_{(k+1)}+s_{(k+1)})$. The direct dominant-strategy double auction is the following.

1. If $k=0$, no trade takes place and nobody pays.
2. If $k\ge1$ and $p_0\in[s_{(k)},b_{(k)}]$, buyers $(1),\dots,(k)$ buy from sellers $(1),\dots,(k)$, all at price $p_0$.
3. If $k\ge1$ and $p_0\notin[s_{(k)},b_{(k)}]$, only buyers $(1),\dots,(k-1)$ and sellers $(1),\dots,(k-1)$ trade; each of these buyers pays $b_{(k)}$, each of these sellers receives $s_{(k)}$, and a budget balancer keeps $(k-1)(b_{(k)}-s_{(k)})\ge0$.

Truthful reporting is a dominant strategy for every buyer and every seller. A trading agent's price does not depend on his own report as long as he trades with positive probability: it is the report at which he would stop trading. Every trade is individually rational under truthful reporting, the mechanism never runs a deficit, and its inefficiency is at most the loss of one efficient trade, the least valuable one, between buyer $(k)$ and seller $(k)$.

## Expansion

Fix the other reports and consider a buyer with value $b$ and report $r$; order the other buyers' reports and the sellers' reports, and let $k$ and $p_0$ be computed with this buyer's trade included. If $p_0\notin[s_k,b_k]$, the buyer trades exactly when $r$ is at least the $k$-th value $b_k$ among the others and then pays $b_k$, so the Vickrey argument applies. If $p_0\in[s_k,b_k]$, he trades at $p_0$ unless his report falls below $p_0$, in which case he is excluded. In both cases the price is the critical report below which he stops trading, so reporting $b$ is optimal. When the buyer ties with another for the $k$-th position and $p_0$ is outside the interval, the mechanism randomizes his exclusion; a buyer with $b\ne b_k$ never reports $b_k$, and a buyer with $b=b_k$ cannot do better than reporting it. The sellers' case is symmetric. The budget balancer receives $0$ in case 2 and $(k-1)(b_{(k)}-s_{(k)})\ge0$ in case 3. The conventions for $b_{(m+1)}$ and $s_{(n+1)}$ matter only when $k=\min\{m,n\}$, where they define $p_0$. Truthful reporting is not the only equilibrium, but it is the only dominant strategy.

Key unstated prerequisites needed before this node is ready for formalization:

- order statistics with uniformly random tie-breaking and the efficient number of trades
- critical-value (threshold) payments for single-parameter agents and their dominant-strategy truthfulness
- the boundary conventions $b_{(m+1)}=\sup\{b:F(b)=0\}$ and $s_{(n+1)}=\inf\{s:G(s)=1\}$

## Depends on

- [Single-parameter quasilinear mechanisms: model, DSIC and IR](../myerson-s-lemma-and-revenue-equivalence/remaining-clauses-of-single-parameter-quasilinear-mechanisms.md)

## Proof depends on

- [Single-parameter quasilinear mechanisms: model, DSIC and IR](../myerson-s-lemma-and-revenue-equivalence/remaining-clauses-of-single-parameter-quasilinear-mechanisms.md)
- [Critical-bid mechanisms are truthful and coincide with Myerson payments](../single-parameter-auctions/critical-bid-mechanisms-are-truthful-and-coincide-with-myerson-payments.md)

## Sources

- R. Preston McAfee, "A dominant strategy double auction", Journal of Economic Theory 56(2), 1992, pp. 434–450, [https://doi.org/10.1016/0022-0531(92)90091-U](https://doi.org/10.1016/0022-0531%2892%2990091-U) (pp. 436–439, section "The direct implementation": conventions (1)–(7), footnote 6, the mechanism, Theorem 1 and Remark 1; p. 435 for the loss of at most one trade and the budget balancer).
