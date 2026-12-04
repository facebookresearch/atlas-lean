# Equilibrium prices bound advertisers' values

In the [position auction](nash-and-symmetric-nash-equilibrium-prices-of-the-position-auction.md) with click-through rates $x_1 > \dots > x_S > 0$ and $x_s = 0$ for $s > S$, write $c_s = \dfrac{p_s x_s - p_{s+1} x_{s+1}}{x_s - x_{s+1}}$ for $s = 1, \dots, S$, the incremental cost per click of slot $s$ over slot $s + 1$; in particular $c_S = p_S$.

1. If the prices $(p_s)$ form a symmetric Nash equilibrium, then $c_s \le v_s \le c_{s-1}$ for $2 \le s \le S$, $v_1 \ge c_1$, and every advertiser without a slot has value at most $p_S$. Consequently $c_1 \ge c_2 \ge \dots \ge c_S$: the expenditure profile, the piecewise linear function through $(0, 0)$ and the points $(x_s, p_s x_s)$, is convex, and the values are slopes of its supporting lines.
2. Conversely, if $p_S > 0$ and $c_1 \ge c_2 \ge \dots \ge c_S$, then every assignment of values with $v_1 \ge c_1$, $c_s \le v_s \le c_{s-1}$ for $2 \le s \le S$, and values in $(0, p_S]$ for the advertisers without a slot makes $(p_s)$ a symmetric Nash equilibrium, and such positive values exist (for instance $v_s = c_s$).
3. If the prices form a Nash equilibrium, then for every slot $s$, $\max_{t > s} \frac{p_s x_s - p_t x_t}{x_s - x_t} \le v_s$ $\le \min_{t < s} \frac{p_{t-1} x_t - p_s x_s}{x_t - x_s}$, so the lower bounds are those of the symmetric equilibrium while the upper bounds involve the whole set of bids.

## Proof sketch

1. The symmetric condition for slots $s$ and $t$ is $v_s(x_s - x_t) \ge p_s x_s - p_t x_t$. With $t = s + 1$ it gives $v_s \ge c_s$; with $t = s - 1$, dividing by $x_s - x_{s-1} < 0$, it gives $v_s \le c_{s-1}$. For an advertiser without a slot, $x = 0$, so the condition against slot $S$ reads $0 \ge (v - p_S)x_S$. Chaining $c_s \le v_s \le c_{s-1}$ gives the monotonicity of the incremental costs, which are the slopes of the expenditure profile.
2. The chosen values satisfy $v_{s-1} \ge c_{s-1} \ge v_s$, so they decrease along the slots, and each value is positive since $c_s \ge c_S = p_S > 0$. The two inequalities above are exactly the symmetric conditions between adjacent slots, including slot $S$ against the first slot without an advertiser, and between two slots without advertisers the condition is $0 \ge 0$. With ordered values the adjacent conditions imply all of them, by the structure of symmetric equilibria.
3. A move down to $t > s$ costs $p_t$, giving the lower bound after dividing by $x_s - x_t > 0$; a move up to $t < s$ costs $p_{t-1}$, giving the upper bound after dividing by $x_s - x_t < 0$.

## Depends on

- [Nash and symmetric Nash equilibrium prices of the position auction](nash-and-symmetric-nash-equilibrium-prices-of-the-position-auction.md)

## Proof depends on

- [Structure of symmetric Nash equilibria of the position auction](structure-of-symmetric-nash-equilibria-of-the-position-auction.md)

## Sources

- Hal R. Varian, "Position Auctions", International Journal of Industrial Organization 25(6) (2007), 1163–1178, doi:10.1016/j.ijindorg.2006.10.002 (available online 16 November 2006), Section 6 (the bounds, inequalities (16)–(18), the three implications and the Nash bounds (19)) and Section 7 (the expenditure profile), pp. 1170–1172.
