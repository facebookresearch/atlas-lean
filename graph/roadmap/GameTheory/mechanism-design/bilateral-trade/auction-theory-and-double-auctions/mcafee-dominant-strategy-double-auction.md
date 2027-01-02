# McAfee dominant-strategy double auction

McAfee's trade-reduction double auction makes truthful reporting a weakly dominant strategy, is individually rational and never runs a deficit, and loses at most the gains from the least valuable efficient trade.

**Setting.** There are $m\geq1$ buyers with unit demand and $n\geq1$ sellers with one unit each; all values and costs lie in $[\underline v,\bar v]$. Traders report values and costs. Sort buyer reports $b_1\geq\cdots\geq b_m$ and seller reports $s_1\leq\cdots\leq s_n$, breaking ties by a fixed order, and set $b_{m+1}=\underline v$ and $s_{n+1}=\bar v$. Let $K$ be the largest $l\leq\min\{m,n\}$ with $b_l\geq s_l$, and $K=0$ if there is none.

**Definition (trade-reduction double auction).** If $K=0$ there is no trade. Otherwise let

$$ p_0=\frac{b_{K+1}+s_{K+1}}{2}. $$

If $s_K\leq p_0\leq b_K$, buyers $1,\dots,K$ buy and sellers $1,\dots,K$ sell, all at price $p_0$. Otherwise buyers $1,\dots,K-1$ buy and each pays $b_K$, sellers $1,\dots,K-1$ sell and each receives $s_K$, and the auctioneer keeps $(K-1)(b_K-s_K)$.

**Theorem (McAfee 1992).**

- Truthful reporting is a weakly dominant strategy for every buyer and every seller.
- Under truthful reporting no trader receives negative utility, and the auctioneer's budget surplus is nonnegative.
- Under truthful reporting, if $K=0$, the realized and efficient gains from trade are both zero, and if $K\ge1$, the realized gains from trade are at least

$$ \sum_{l=1}^{K}(b_l-s_l)-(b_K-s_K)\geq\Big(1-\frac1K\Big)\sum_{l=1}^{K}(b_l-s_l). $$

## Depends on

None.

## Proof depends on

None.

## Sources

- R. P. McAfee, A dominant strategy double auction, Journal of Economic Theory 56(2) (1992) 434-450: [doi:10.1016/0022-0531(92)90091-u](https://doi.org/10.1016/0022-0531(92)90091-u).
