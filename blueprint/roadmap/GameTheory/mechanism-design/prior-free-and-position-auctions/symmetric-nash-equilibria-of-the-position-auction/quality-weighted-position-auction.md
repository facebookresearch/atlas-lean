# Quality-weighted position auction

Modify the [position auction](nash-and-symmetric-nash-equilibrium-prices-of-the-position-auction.md) so that each advertiser $a$ also has an ad quality $e_a > 0$: an advertiser of quality $e$ in slot $t$ receives $e\,x_t$ clicks; advertisers are ranked by $e_a b_a$; and the advertiser in slot $s$ pays per click the least amount that keeps its slot, $q_{ss} = b_{s+1} e_{s+1} / e_s$, where slot indices label the advertisers in rank order. To occupy slot $t$ instead it would pay $q_{st} = b_{t+1} e_{t+1} / e_s$ per click. Call the bids an equilibrium if every advertiser prefers its slot to every other slot at these prices:

$$(v_s - q_{ss})\,e_s x_s \;\ge\; (v_s - q_{st})\,e_s x_t \quad \text{for all slots } s, t.$$

With the quality-weighted prices $p_s = b_{s+1} e_{s+1}$, these conditions are exactly the symmetric Nash equilibrium conditions of the position auction for the values $e_s v_s$:

$$(e_s v_s - p_s)\,x_s \;\ge\; (e_s v_s - p_t)\,x_t \quad \text{for all slots } s, t.$$

Hence every result on symmetric equilibria applies with values $e_s v_s$ and prices $p_s$; in particular the [bounds on values](equilibrium-prices-bound-advertisers-values.md) give $c_s \le e_s v_s \le c_{s-1}$ with the incremental costs $c_s$ of the prices $p_s$ (inequalities (21)–(23)).

## Proof sketch

Substitute $q_{st} = b_{t+1}e_{t+1}/e_s$ and multiply out: $(v_s - q_{st})e_s x_t = (e_s v_s - b_{t+1}e_{t+1})x_t$ $= (e_s v_s - p_t)x_t$, and in the same way for $t = s$. The bounds follow from the bounds on values applied to the values $e_s v_s$.

## Depends on

- [Nash and symmetric Nash equilibrium prices of the position auction](nash-and-symmetric-nash-equilibrium-prices-of-the-position-auction.md)

## Proof depends on

- [Equilibrium prices bound advertisers' values](equilibrium-prices-bound-advertisers-values.md)

## Sources

- Hal R. Varian, "Position Auctions", International Journal of Industrial Organization 25(6) (2007), 1163–1178, doi:10.1016/j.ijindorg.2006.10.002 (available online 16 November 2006), Section 8, equation (20) and inequalities (21)–(23), pp. 1173–1174. The source calls these conditions Nash equilibrium; they compare every slot at the price $q_{st}$, as in the symmetric conditions.
