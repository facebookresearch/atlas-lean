# Nash and symmetric Nash equilibrium prices of the position auction

There are $S$ slots with click-through rates $x_1 > x_2 > \dots > x_S > 0$, and $x_s = 0$ for $s > S$. Advertisers have values per click $v > 0$ and bid; they are ranked by bid, the advertiser in slot $s$ is labelled $s$ and has value $v_s$ and bid $b_s$, with $b_1 \ge b_2 \ge \cdots$, and pays $p_s = b_{s+1}$ per click, the bid of the advertiser ranked just below. There are more advertisers than slots. Bids are chosen simultaneously under complete information.

Prices $(p_s)$ form a *Nash equilibrium* (NE) if no advertiser gains by moving to another slot given that a move down to slot $t$ costs the price $p_t$ paid there while a move up to slot $t$ costs the bid $b_t = p_{t-1}$ of its occupant:

$$(v_s - p_s)\,x_s \ge (v_s - p_t)\,x_t \ (t > s), \qquad (v_s - p_s)\,x_s \ge (v_s - p_{t-1})\,x_t \ (t < s).$$

They form a *symmetric Nash equilibrium* (SNE) if $(v_s - p_s)\,x_s \ge (v_s - p_t)\,x_t$ for all slots $s, t$, equivalently $v_s(x_s - x_t) \ge p_s x_s - p_t x_t$ for all $s, t$. With $u_{as} = v_a x_s$ and slot prices $p_s x_s$, the SNE inequalities are exactly the supporting-price conditions of the assignment game.

## Depends on

None.

## Proof depends on

None.

## Sources

- Hal R. Varian, "Position Auctions", International Journal of Industrial Organization 25(6) (2007), 1163–1178, doi:10.1016/j.ijindorg.2006.10.002 (available online 16 November 2006), Section 1 (model), Section 2 (Definitions 1–2) and Section 4 (assignment game).
