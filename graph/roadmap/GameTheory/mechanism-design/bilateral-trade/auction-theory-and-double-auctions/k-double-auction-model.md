# k-double auction

The $k$-double auction is a sealed-offer market for a homogeneous good: buyers submit bids, sellers submit asks, and a single price is set as the weighted average, with fixed weight $k$, of the two offers that bound the market-clearing interval.

**Setting.** Fix integers $m\geq1$ (buyers) and $n\geq1$ (sellers) and a parameter $k\in[0,1]$. Each buyer wants at most one unit and submits a bid $b_i\geq0$; each seller owns one unit and submits an ask $s_j\geq0$. Ties among offers are broken by a fixed order on traders, so the $m+n$ offers are listed as $z_{(1)}\leq z_{(2)}\leq\cdots\leq z_{(m+n)}$ with a well-defined position for every trader.

**Definition (k-double auction).** The price is

$$ p=(1-k)\,z_{(m)}+k\,z_{(m+1)}. $$

Every buyer whose bid occupies one of the top $n$ positions $m+1,\dots,m+n$ buys one unit at price $p$, and every seller whose ask occupies one of the bottom $m$ positions $1,\dots,m$ sells one unit at price $p$; all other traders do not trade. A buyer with value $v$ who buys earns $v-p$, a seller with cost $c$ who sells earns $p-c$, and non-traders earn $0$.

**Remarks.**

- Exactly $n$ offers lie in the top $n$ positions, so the number of buyers there equals $n$ minus the number of sellers there, which is the number of sellers in the bottom $m$ positions; hence the rule is feasible, and up to ties every price in $[z_{(m)},z_{(m+1)}]$ clears the reported market.
- For $m=n=1$ trade occurs when $b>s$, does not occur when $b<s$, and the tie $b=s$ is resolved by the fixed order; the trading price is $kb+(1-k)s$. The case $k=1/2$ is the split-the-difference rule.

## Depends on

None.

## Proof depends on

None.

## Sources

- K. Chatterjee and W. Samuelson, Bargaining under Incomplete Information, Operations Research 31(5) (1983) 835-851: [doi:10.1287/opre.31.5.835](https://doi.org/10.1287/opre.31.5.835) (bilateral case).
- A. Rustichini, M. A. Satterthwaite and S. R. Williams, Convergence to Efficiency in a Simple Market with Incomplete Information, Econometrica 62(5) (1994) 1041-1063: [doi:10.2307/2951506](https://doi.org/10.2307/2951506) (many-trader case).
