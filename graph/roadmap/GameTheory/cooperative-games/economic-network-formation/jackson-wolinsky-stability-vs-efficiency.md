# Jackson–Wolinsky theorem: pairwise stability versus efficiency

No reasonable way of dividing value guarantees that some efficient network is stable. Precisely, in the [pairwise-stable network formation model](pairwise-stable-network-formation-model.md) with $n\ge3$ players, there is no allocation rule $Y$ that is anonymous and component balanced and such that, for every component additive value function $v$, at least one efficient network is pairwise stable for $v$ and $Y$.

In the connections model the efficient networks, called strongly efficient by Jackson and Wolinsky, are: the complete network alone if $c\lt \delta-\delta^2$; the stars, that is, the networks with $n-1$ links all sharing one center player, unique up to relabeling the center, if $\delta-\delta^2\lt c\lt \delta+\frac{(n-2)\delta^2}{2}$; and the empty network alone if $c\gt \delta+\frac{(n-2)\delta^2}{2}$.

## Depends on

- [Pairwise-stable network formation model](pairwise-stable-network-formation-model.md)

## Expansion

1. **Three players.** Take $N=\{1,2,3\}$ and $0\lt \varepsilon\lt 1/6$. Let $v$ equal $1$ on each one-link network, $1+\varepsilon$ on each two-link line, and $1$ on the complete network. It is component additive, and the efficient networks are exactly the lines.
2. **Forced payoffs.** Component balance gives each linked player $1/2$ in a one-link network and the isolated player $0$. Anonymity gives each player $1/3$ in the complete network, and in the line with center $k$ it gives the two ends the same payoff $(1+\varepsilon-a)/2$, where $a$ is the center's payoff.
3. **No efficient network is stable.** If the line is pairwise stable, the center does not want to cut a link, so $a\ge1/2$. Then each end gets at most $\frac14+\frac{\varepsilon}{2}\lt \frac13$, so the two ends both strictly gain by linking to form the complete network, contradicting pairwise stability.
4. **More players.** For $n\gt 3$, define $v$ component by component: $v(h)=1$, $1+\varepsilon$, or $1$ when $N(h)\subseteq\lbrace 1,2,3\rbrace$ and $h$ is a single link, a two-link line, or the triangle, respectively, and $v(h)=0$ for every other component. Then $v$ is component additive, and a network is efficient exactly when one of its components is a two-link line on $\lbrace 1,2,3\rbrace$. Every permutation of $\lbrace 1,2,3\rbrace$ that fixes the other players leaves $v$ unchanged, so steps 2 and 3 apply to the component on $\lbrace 1,2,3\rbrace$ with the rest of the network held fixed.
5. **Connections model.** A link between two players at distance $2$ or more adds at least $\delta-\delta^2$ in direct benefit, which gives the complete network for small $c$. A star connects all players with $n-1$ links at distance at most $2$, which beats every other connected network when $c\gt \delta-\delta^2$. Comparing the star's value with zero gives the upper threshold.

## Sources

- Matthew O. Jackson and Asher Wolinsky, "A Strategic Model of Social and Economic Networks", *Journal of Economic Theory* 71(1):44–74, 1996, [doi:10.1006/jeth.1996.0108](https://doi.org/10.1006/jeth.1996.0108), Theorem 1 (Section 4) for the impossibility and Proposition 1 (Section 3.1.1) for the efficient networks of the connections model.
