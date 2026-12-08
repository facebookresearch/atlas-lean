# Structure of symmetric Nash equilibria of the position auction

In the position auction with $x_1 > \dots > x_S > 0 = x_{S+1}$ and values $v > 0$, every symmetric Nash equilibrium satisfies $v_s \ge p_s$ for every slot $s$ and, for every slot $s \ge 2$:

1. $v_{s-1} \ge v_s$, so values decrease along the slots and the assignment is efficient;
2. $p_{s-1} x_{s-1} > p_s x_s$ and $p_{s-1} \ge p_s$, with $p_{s-1} > p_s$ whenever $v_s > p_s$.

Every SNE is an NE. Moreover, with values ordered $v_1 \ge v_2 \ge \cdots$, the SNE inequalities hold for all pairs of slots as soon as they hold between every pair of adjacent slots.

## Proof sketch

Comparing slot $s$ with the empty slot $S+1$ gives $v_s \ge p_s$. Adding the SNE inequalities for $(s,t)$ and $(t,s)$ gives $(v_t - v_s)(x_t - x_s) \ge 0$, hence (1). The inequality for a move from $s$ to $s-1$ gives $p_{s-1} x_{s-1} \ge p_s x_s + v_s(x_{s-1} - x_s)$, which yields (2) using $v_s > 0$ and $v_s \ge p_s$; every SNE is then an NE since $p_{t-1} \ge p_t$. For the last claim, add adjacent inequalities, replacing lower values by the higher value $v_1 \ge v_2$ where needed.

## Depends on

- [Nash and symmetric Nash equilibrium prices of the position auction](nash-and-symmetric-nash-equilibrium-prices-of-the-position-auction.md)

## Proof depends on

None.

## Sources

- Hal R. Varian, "Position Auctions", International Journal of Industrial Organization 25(6) (2007), 1163–1178, doi:10.1016/j.ijindorg.2006.10.002 (available online 16 November 2006), Section 2, Facts 1–5.
