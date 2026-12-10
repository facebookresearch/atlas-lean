
# Every wage in the bargaining set is a demand-game equilibrium

In a state $s$ of the [matching economy with a bargaining set](matching-economy-with-a-bargaining-set.md), consider the demand game in which the worker bids $w_L$ and the employer bids $w_H$ simultaneously. If $w_L \le w_H$, the match forms at the wage $\kappa w_L + (1 - \kappa) w_H$ for a fixed $\kappa \in (0, 1)$. Otherwise there is no match, and the worker gets $\underline w_s$ and the employer $0$, measured as wage-equivalents. Then for every $w \in B_s$, the bids $w_L = w_H = w$ form a Nash equilibrium with agreed wage $w$.

## Depends on

- [Matching economy with a bargaining set](matching-economy-with-a-bargaining-set.md)

## Proof depends on

The proof is a check of best responses; it cites no outside theorem.

Given $w_H = w$, the worker's payoff from bidding $w_L \le w$ is $\kappa w_L + (1 - \kappa) w$, which increases in $w_L$ and is at most $w$. Bidding above $w$ gives $\underline w_s \le w$. So $w_L = w$ is a best response. Given $w_L = w$, the employer's payoff from bidding $w_H \ge w$ is $\bar w_s - (\kappa w + (1 - \kappa) w_H)$, which decreases in $w_H$ and is largest at $w_H = w$, where it equals $\bar w_s - w \ge 0$. Bidding below $w$ gives $0$. So $w_H = w$ is a best response.

## Sources
- R. E. Hall, "Employment fluctuations with equilibrium wage stickiness", *American Economic Review* 95(1):50–65, 2005, <https://doi.org/10.1257/0002828053828482> (version read: the typeset journal article): Section I.D, the Nash demand game and the claim that every wage in the bargaining set is a Nash equilibrium.
