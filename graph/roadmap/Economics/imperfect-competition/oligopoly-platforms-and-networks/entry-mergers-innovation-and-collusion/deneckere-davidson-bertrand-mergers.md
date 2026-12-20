# Deneckere-Davidson profitable Bertrand mergers

In symmetric differentiated-products price competition with substitutes and upward-sloping best responses, any merger raises every equilibrium price, is profitable for its members, benefits outsiders even more, and becomes more profitable as the merging coalition grows.

**Setting.** Firms $i=1,\dots,n$ with $n\ge 2$ sell symmetric differentiated substitutes with demand $D_i(p)$ and common constant marginal cost $c$. Assume $\partial D_i/\partial p_i<0<\partial D_i/\partial p_j$ for $j\ne i$, each profit $\pi_i=(p_i-c)D_i(p)$ is strictly quasi-concave in $p_i$, best responses are increasing with slopes in $[0,1)$, and for every coalition $I$ the game in which $I$ maximizes $\sum_{i\in I}\pi_i$ has a unique equilibrium $p^I$, with $p^0$ the no-merger equilibrium.

**Theorem (Deneckere and Davidson 1985).** For every coalition $I$ with $2\le|I|\le n$:

- $p^I_j>p^0_j$ for every firm $j$;
- $\sum_{i\in I}\pi_i(p^I)>\sum_{i\in I}\pi_i(p^0)$;
- $\pi_j(p^I)>\pi_j(p^0)$ for every $j\notin I$, and in the symmetric case each outsider gains more than each insider;
- for coalitions $I\subset I'$, prices under $I'$ are at least those under $I$, and the per-member profit of the coalition increases with its size.

## Depends on

- [Differentiated Bertrand game](../oligopoly-and-product-differentiation/differentiated-bertrand-game.md)

## Proof depends on

- [Differentiated Bertrand game](../oligopoly-and-product-differentiation/differentiated-bertrand-game.md)

## Expansion

- Merging internalizes the positive cross-price effects, shifting insiders' best responses upward.
- With increasing best responses the game is supermodular; monotone comparative statics plus uniqueness give $p^I\ge p^0$, strictly by the strict upward shift.
- Insiders can play $p^0_I$ against the higher rival prices and already earn more, since each $\pi_i$ increases in rivals' prices; joint optimization does weakly better.
- Outsiders gain because rivals' prices rose and they free-ride without restraining their own price; enlarging $I$ shifts best responses further, giving the size monotonicity.

## Sources

- Raymond Deneckere and Carl Davidson, Incentives to form coalitions with Bertrand competition, RAND Journal of Economics 16(4) (1985), 473-486: [doi:10.2307/2555507](https://doi.org/10.2307/2555507)
