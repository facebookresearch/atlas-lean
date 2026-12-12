# Ausubel clinching auction

In Ausubel's ascending clinching auction for identical units, a bidder clinches a unit whenever her rivals' total demand falls below supply, paying the current price; sincere bidding is then an ex post perfect equilibrium whose outcome equals the Vickrey outcome.

**Setting.** There are $K\geq1$ identical indivisible units and $n\geq2$ bidders with quasilinear utility. Bidder $i$ has private marginal values $v_i(1)\geq v_i(2)\geq\cdots\geq v_i(K)\geq0$, and her value for $q$ units is $\sum_{l=1}^q v_i(l)$. Assume all marginal values are distinct across bidders. A price clock $p$ rises continuously from $0$; at each $p$ every bidder reports a demand $d_i(p)\in\{0,\dots,K\}$, nonincreasing in $p$, and reported demands are publicly observed.

**Definition (clinching).** At price $p$ bidder $i$ has clinched

$$ C_i(p)=\max\Big\{0,\;K-\sum_{j\neq i}d_j(p)\Big\} $$

units, and each unit is paid for at the price at which it is clinched. On the discrete clock of Ausubel's alternative auction, each bid is at least the quantity already clinched and at most the previous bid. At the first clock price at which aggregate demand is at most $K$, the monotone terminal rationing rule assigns all $K$ units, with each final assignment lying between the bidder's last and penultimate demands; final unclinched units are paid for at the stopping price. If the last available clock price is reached with excess demand, use the source's monotone oversubscription rule as well. Sincere bidding chooses the smallest utility-maximizing demand at the current price, clipped to the activity and previous-clinch bounds.

**Theorem (Ausubel 2004).** Sincere bidding by all bidders is an ex post perfect equilibrium. Under sincere bidding the allocation maximizes total value, and each bidder's total payment equals her payment in the multi-unit Vickrey auction.

## Expansion

- Under sincere bidding the clock stops where the $K$ highest marginal values exceed the price, so the final allocation is efficient.
- Bidder $i$ clinches her $l$-th unit exactly when the rivals' demand drops from $K-l+1$ to $K-l$, at a price equal to a displaced rival marginal value; summing gives the Vickrey payment.
- Since $i$'s payments are determined by rivals' demands, no deviation can improve on the Vickrey payoff given any history, which yields ex post perfection.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. M. Ausubel, An Efficient Ascending-Bid Auction for Multiple Objects, American Economic Review 94(5) (2004) 1452-1475: [doi:10.1257/0002828043052330](https://doi.org/10.1257/0002828043052330).
