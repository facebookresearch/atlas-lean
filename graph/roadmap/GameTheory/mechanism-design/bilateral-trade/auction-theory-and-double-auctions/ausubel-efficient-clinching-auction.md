# Ausubel clinching auction

In Ausubel's ascending clinching auction for identical units, a bidder clinches a unit whenever her rivals' total demand falls below supply, paying the current price; sincere bidding is then an ex post perfect equilibrium whose outcome equals the Vickrey outcome.

**Setting.** There are $K\geq1$ identical indivisible units and $n\geq2$ bidders with quasilinear utility. Bidder $i$ has private marginal values $v_i(1)\geq v_i(2)\geq\cdots\geq v_i(K)\geq0$, and her value for $q$ units is $\sum_{l=1}^q v_i(l)$. Assume all marginal values are distinct across bidders. A price clock $p$ rises continuously from $0$; at each $p$ every bidder reports a demand $d_i(p)\in\{0,\dots,K\}$, and reported demands are publicly observed. Each $d_i$ is right-continuous and nonincreasing in $p$, starts from the left limit $K$ at $p=0$, and is never below the number of units the bidder has already clinched; at some finite price total demand is at most $K$. (Without right-continuity there need not be a first such price: for $K=1$ take two demands equal to $1$ up to and including $p=1$ and $0$ after it.)

**Definition (clinching).** At price $p$ bidder $i$ has clinched

$$ C_i(p)=\max\Big\{0,\;K-\sum_{j\neq i}d_j(p)\Big\} $$

units, and each unit is paid for at the price at which it is clinched. This formula applies only while aggregate demand exceeds $K$. The clock stops at the first price at which aggregate demand is at most $K$, and there the monotone terminal rationing rule assigns exactly $K$ units, each final assignment lying between the bidder's demand at the stopping price and its left limit there and being at least what she has clinched; units not clinched before are paid for at the stopping price. The formula itself cannot be used at a jump: for $K=1$ and two demands that drop together from $1$ to $0$ at price $1$, neither bidder has clinched before, and it would give each of them the unit. On the discrete clock of Ausubel's alternative auction, each bid is moreover at least the quantity already clinched and at most the previous bid, and if the last available clock price is reached with excess demand, the source's monotone oversubscription rule is used as well; on a coarse grid the stopping price need not equal a displaced value, so the exact payments below are those of the continuous clock. Sincere bidding chooses the smallest utility-maximizing demand at the current price, clipped to the activity and previous-clinch bounds.

**Theorem (Ausubel 2004).** Sincere bidding by all bidders is an ex post perfect equilibrium. Under sincere bidding the allocation maximizes total value, and each bidder's total payment equals her payment in the multi-unit Vickrey auction.

## Expansion

- Under sincere bidding the clock stops at the $(K+1)$-st highest marginal value, and the terminal rationing assigns the units to $K$ highest marginal values, so the final allocation is efficient.
- Bidder $i$ pays for her $l$-th unit the price at which the rivals' demand first falls to $K-l$ or below, which is a displaced rival marginal value; when a rival drops several units at once, several units are clinched at one price. Summing gives the Vickrey payment.
- Since $i$'s payments are determined by rivals' demands, no deviation from the start improves on the Vickrey payoff. For ex post perfection show separately that after every history, also off the path, sincere bidding within the activity and previous-clinch bounds is optimal when the rivals bid sincerely from then on.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. M. Ausubel, An Efficient Ascending-Bid Auction for Multiple Objects, American Economic Review 94(5) (2004) 1452-1475: [doi:10.1257/0002828043052330](https://doi.org/10.1257/0002828043052330).
