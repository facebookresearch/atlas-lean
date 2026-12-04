# Upper and lower recursions bound equilibrium bids and revenue

In the position auction with $x_1 > \dots > x_S > 0 = x_{S+1}$, values $v_1 \ge v_2 \ge \cdots > 0$ along the slots, more advertisers than slots, and prices $p_s = b_{s+1}$, bids form a symmetric Nash equilibrium if and only if for every $s = 2, \dots, S+1$

$$v_{s-1}(x_{s-1} - x_s) + b_{s+1} x_s \;\ge\; b_s x_{s-1} \;\ge\; v_s(x_{s-1} - x_s) + b_{s+1} x_s .$$

Taking the bound on either side with equality gives the recursions $b^U_s x_{s-1} = v_{s-1}(x_{s-1} - x_s) + b_{s+1} x_s$ and $b^L_s x_{s-1} = v_s(x_{s-1} - x_s) + b_{s+1} x_s$, with solutions

$$b^U_s x_{s-1} = \sum_{t \ge s} v_{t-1}(x_{t-1} - x_t), \qquad b^L_s x_{s-1} = \sum_{t \ge s} v_t (x_{t-1} - x_t);$$

in the lower solution the first excluded advertiser bids his value. Summing over slots gives the largest and smallest SNE revenues. The lower solution gives the minimal locally envy-free prices. The upper solution has exactly the maximum revenue over all Nash equilibria, while the minimum NE revenue is at most the lower SNE revenue:

$$\max \text{NE revenue} = \text{upper SNE revenue} \ge \text{lower SNE revenue} \ge \min \text{NE revenue}.$$

## Proof sketch

The two displayed inequalities are the conditions that slot $s-1$ does not prefer slot $s$ and slot $s$ does not prefer slot $s-1$; one-step verification makes them sufficient. For the revenue identity, every NE satisfies $p_s x_s \le p_{s+1} x_{s+1} + v_s(x_s - x_{s+1})$, which the upper recursion satisfies with equality starting from $p_S \le v_S$, so NE prices are at most the upper SNE prices; and every SNE is an NE.

## Depends on

- [Nash and symmetric Nash equilibrium prices of the position auction](nash-and-symmetric-nash-equilibrium-prices-of-the-position-auction.md)
- [Position auction and locally envy-free assignment](../position-auction-and-locally-envy-free-assignment.md)

## Proof depends on

- [Structure of symmetric Nash equilibria of the position auction](structure-of-symmetric-nash-equilibria-of-the-position-auction.md)
- [Position assignments are optimal iff supported by locally envy-free prices](../position-assignments-are-optimal-iff-supported-by-locally-envy-free-prices.md)
- [Existence of a locally envy-free equilibrium of the generalized second-price auction](../existence-of-a-locally-envy-free-equilibrium-of-the-generalized-second-price-auc.md)

## Sources

- Hal R. Varian, "Position Auctions", International Journal of Industrial Organization 25(6) (2007), 1163–1178, doi:10.1016/j.ijindorg.2006.10.002 (available online 16 November 2006), Section 2 (inequalities (5)–(11)), Section 3 (Fact 6), Section 4 (locally envy-free equilibrium as the lower bound of the symmetric equilibria) and Section 5 (equations (14)–(15)).
