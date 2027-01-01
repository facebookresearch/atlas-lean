# Deneckere-Davidson profitable Bertrand mergers

In symmetric differentiated-products price competition with substitutes, suppose that a higher price of one firm raises the marginal profit of every other firm and of every merging coalition, so that best responses slope upward. Then any merger raises every equilibrium price, is profitable for its members, benefits outsiders even more, and becomes more profitable as the merging coalition grows.

**Setting.** Firms $i=1,\dots,n$ with $n\ge 2$ sell symmetric differentiated substitutes with twice continuously differentiable demand $D_i(p)$ and common constant marginal cost $c$, at prices in an interval $[c,\bar p]$. Assume $\partial D_i/\partial p_i<0<\partial D_i/\partial p_j$ for $j\ne i$. Let $\pi_i=(p_i-c)D_i(p)$ and, for a coalition $I$ (possibly a single firm), $\Pi_I=\sum_{i\in I}\pi_i$. For every coalition $I$ assume that

- $\Pi_I$ is strictly concave in the prices of its members;
- $\partial^2\Pi_I/\partial p_i\,\partial p_l>0$ for every $i\in I$ and every $l\ne i$;
- the game in which $I$ maximizes $\Pi_I$ and each other firm its own profit has a unique equilibrium $p^I$, and all prices in it lie strictly between $c$ and $\bar p$.

Let $p^0$ be the no-merger equilibrium. By the first two assumptions best responses are increasing. Increasing best responses, with slopes in $[0,1)$, are not enough by themselves: a firm whose best response has slope $0$ does not raise its price after a merger of others.

**Theorem (Deneckere and Davidson 1985), under these assumptions.** For every coalition $I$ with $2\le|I|\le n$:

- $p^I_j>p^0_j$ for every firm $j$;
- $\sum_{i\in I}\pi_i(p^I)>\sum_{i\in I}\pi_i(p^0)$;
- $\pi_j(p^I)>\pi_j(p^0)$ for every $j\notin I$, and in the symmetric case each outsider gains more than each insider;
- for coalitions $I\subset I'$, prices under $I'$ are at least those under $I$, and the per-member profit of the coalition increases with its size.

**Linear demand.** The assumptions hold for $c=0$, prices in $[0,1]$ and $D_i(p)=1-p_i+a\sum_{j\ne i}p_j$ with $0<a<\frac{1}{2(n-1)}$. If $k$ firms merge, the first-order conditions give one price $p$ for the insiders and $s=\big(1-\frac{a(k-1)}{2+a}\big)p$ for the outsiders; an insider earns $(1-a(k-1))p^2$ and an outsider $s^2$, which is more.

## Depends on

- [Differentiated Bertrand game](../oligopoly-and-product-differentiation/differentiated-bertrand-game.md)

## Proof depends on

- [Differentiated Bertrand game](../oligopoly-and-product-differentiation/differentiated-bertrand-game.md)

## Expansion

- Merging internalizes the positive cross-price effects, shifting insiders' best responses upward: at $p^0$ the derivative of $\Pi_I$ in each insider's price is positive, while an outsider's marginal profit is zero.
- The positive cross derivatives make the merged game supermodular; monotone comparative statics plus uniqueness give $p^I\ge p^0$, strictly by the strict upward shift. In detail, the merged game with all prices restricted to be at least $p^0$ has an equilibrium by concavity. In it no insider charges $p^0_i$: at that price, with all other prices at least those of $p^0$, the derivative of $\Pi_I$ in its price is positive. Then, by the positive cross derivatives, no outsider charges $p^0_j$ either. So the restriction does not bind and this equilibrium is $p^I$. Starting from $p^I$ instead of $p^0$, the same argument compares $I$ with a larger coalition.
- If there are outsiders, insiders can play $p^0_I$ against the higher rival prices and already earn more, since each $\pi_i$ increases in rivals' prices; joint optimization does weakly better. When all firms merge there are no rival prices to rise; then $p^0$ is not a joint optimum, because the cross-price effects are positive at positive markups, and joint optimization does strictly better.
- Outsiders gain because rivals' prices rose and they free-ride without restraining their own price. By symmetry the insiders share one price and the outsiders another. The outsiders' price is lower: an insider's marginal own profit is negative and an outsider's is zero, which concavity and the positive cross derivatives rule out if the outsiders' price is at least the insiders'. So an outsider that charged the insiders' price would face higher rival prices than an insider does and earn more, and in equilibrium it earns at least that.
- Enlarging $I$ shifts best responses further, giving the size monotonicity. The larger coalition can keep the old prices of its members and face outside prices at least as high, and its new members earned at least as much before as the old ones; since the old prices are no longer a joint optimum, profit per member rises.

## Sources

- Raymond Deneckere and Carl Davidson, Incentives to form coalitions with Bertrand competition, RAND Journal of Economics 16(4) (1985), 473-486: [doi:10.2307/2555507](https://doi.org/10.2307/2555507)
