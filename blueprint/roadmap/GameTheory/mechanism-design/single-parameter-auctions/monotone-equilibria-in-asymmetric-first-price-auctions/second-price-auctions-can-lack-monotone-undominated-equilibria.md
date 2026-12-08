# Second-price auctions can lack monotone undominated equilibria

Under Assumptions A.1 and A.2 a second-price auction need not have a monotone pure-strategy equilibrium in undominated strategies. Three bidders: $s_1 \in \{1, 2\}$, $s_2 \in \{0, 4\}$, $s_3 \in \{0, 3\}$, with $s_1$ and $s_3$ perfectly correlated (both low or both high with probability $1/2$ each) and $s_2$ independent, low with probability $p \in (2/3, 1)$; values are $v_1 = s_1 + s_2$, $v_2 = s_2$, $v_3 = s_3$. In every undominated equilibrium $b_1(1) \in (4, 5]$ and $b_1(2) < 3$, so bidder 1's strategy is not nondecreasing. (The example has discrete signals but can be smoothed to satisfy A.1 and A.2.)

## Proof sketch

Bidders 2 and 3 have private values, so their only undominated strategy is to bid their value. At $s_1 = 1$, bidder 3 bids $0$ and bidder 1's value $1 + s_2$ always exceeds the highest other bid, so bidder 1 must win surely without exceeding its maximal value $5$. At $s_1 = 2$, bidder 3 bids $3$, so a bid above $4$ earns $p(2 - 3) + (1 - p)(6 - 4) < 0$ because $p > 2/3$, any bid from $3$ to $4$ also earns a negative payoff, and bidder 1 bids below $3$.

## Depends on

- [Asymmetric first-price auctions with affiliated signals](asymmetric-first-price-auctions-with-affiliated-signals.md)

## Proof depends on

None.

## Sources

- Philip J. Reny and Shmuel Zamir, "On the Existence of Pure Strategy Monotone Equilibria in Asymmetric First-Price Auctions", Econometrica 72(4) (2004), 1105–1125, doi:10.1111/j.1468-0262.2004.00527.x, Section 6 (pp. 1118–1119).
