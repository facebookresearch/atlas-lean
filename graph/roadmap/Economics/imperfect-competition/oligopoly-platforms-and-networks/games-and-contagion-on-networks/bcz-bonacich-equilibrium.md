# Ballester–Calvó-Armengol–Zenou equilibrium as Bonacich centrality

In the linear-quadratic network game with complementarity $\lambda$, if $\lambda$ times the spectral radius of the network is below one, the game has exactly one Nash equilibrium, it is interior, and each player's effort is proportional to Bonacich centrality.

**Setting.** Let $\Gamma(G,\alpha,\lambda)$ be the linear-quadratic network game on $n\ge 2$ players with $G\ge 0$, $g_{ii}=0$, $\alpha>0$ and $\lambda\ge 0$, and let $b(G,\lambda)=(I-\lambda G)^{-1}\mathbf 1$.

**Theorem (Ballester, Calvó-Armengol and Zenou 2006).** If $\lambda\rho(G)<1$, then $\Gamma(G,\alpha,\lambda)$ has a unique Nash equilibrium $x^*$, and

$$
x^*=\alpha\,b(G,\lambda),
$$

so $x_i^*\ge\alpha>0$ for every $i$. The equilibrium payoff of player $i$ is $u_i(x^*)=\tfrac12(x_i^*)^2$.

**Proof sketch.** At any equilibrium $x\ge 0$, the inner term $\alpha+\lambda(Gx)_i$ is at least $\alpha>0$, so the best-response maximum is attained by the inner term and $x=\alpha\mathbf 1+\lambda Gx$. Hence $(I-\lambda G)x=\alpha\mathbf 1$, and invertibility gives the formula; conversely this vector is nonnegative and satisfies every best-response condition. Substituting the first-order condition $x_i^*=\alpha+\lambda(Gx^*)_i$ into $u_i$ yields the payoff.

## Depends on

- [Linear-quadratic network game](linear-quadratic-network-game.md)
- [Bonacich centrality](bonacich-centrality.md)

## Proof depends on

- [Linear-quadratic network game](linear-quadratic-network-game.md)
- [Bonacich centrality](bonacich-centrality.md)

## Sources

- Ballester, C., Calvó-Armengol, A. and Zenou, Y. (2006). Who's who in networks. Wanted: the key player. Econometrica 74(5), 1403–1417. [doi:10.1111/j.1468-0262.2006.00709.x](https://doi.org/10.1111/j.1468-0262.2006.00709.x)
