# Capacity-then-price duopoly model

In the capacity-then-price duopoly, inverse demand $P:[0,\infty)\to[0,\infty)$ is continuous and has a choke quantity $X_0\gt 0$: on $[0,X_0)$ it is positive, strictly decreasing, concave, and twice continuously differentiable, and $P(X)=0$ for $X\ge X_0$. Continuity at the choke quantity means $P(X)\to0$ as $X\uparrow X_0$, so $P$ maps $[0,X_0]$ bijectively onto $[0,P(0)]$. Demand $D:[0,\infty)\to[0,X_0]$ is defined at every price: for $0\le p\le P(0)$, $D(p)$ is the unique $X\in[0,X_0]$ with $P(X)=p$, and $D(p)=0$ for $p\ge P(0)$. In particular $D(0)=X_0$, $D(P(0))=0$, and $D$ is continuous and strictly decreasing on $[0,P(0)]$. Capacity costs $b:[0,\infty)\to[0,\infty)$ satisfy $b(0)=0$, $b$ convex and twice continuously differentiable, and $0\lt b'(0)\lt P(0)$; hence $b'\gt 0$ and $b$ is strictly increasing. Production up to capacity is costless. The game has two stages.

1. In stage 1, firms $1,2$ choose capacities $\bar x_1,\bar x_2\ge0$ simultaneously, and both capacities become public.
2. In stage 2, firms choose prices $p_1,p_2\ge0$ simultaneously; mixed strategies are allowed. If $p_i\lt p_j$, firm $i$ sells $\min\{\bar x_i,D(p_i)\}$ and firm $j$ sells $\min\{\bar x_j,\max\{0,D(p_j)-\bar x_i\}\}$ (efficient rationing). If $p_1=p_2=p$, firm $i$ sells $\min\{\bar x_i,\max\{D(p)/2,\,D(p)-\bar x_j\}\}$.

Firm $i$ earns $p_i$ times its sales minus $b(\bar x_i)$. Each capacity pair $(\bar x_1,\bar x_2)$ starts a *price subgame*, in which capacity costs are sunk and each firm maximizes its expected revenue. A *subgame-perfect equilibrium* specifies a capacity for each firm and, for every capacity pair, a possibly mixed Nash equilibrium of that price subgame, such that the capacities form a Nash equilibrium of the stage-1 game whose payoffs are the resulting expected revenues minus capacity costs.

A *Cournot equilibrium with cost $b$* is a pair $(x^C_1,x^C_2)$ with $x^C_i\in\arg\max_{x\ge0}\big(xP(x+x^C_j)-b(x)\big)$ for $i\ne j$.

## Sources

- David M. Kreps and José A. Scheinkman, *Quantity Precommitment and Bertrand Competition Yield Cournot Outcomes*, *The Bell Journal of Economics* 14(2):326–337, 1983, [doi:10.2307/3003636](https://doi.org/10.2307/3003636), Section 2 (pp. 327–328): the two-stage game in which capacities are installed simultaneously and made public before simultaneous price setting, production up to capacity at zero cost, the efficient rationing rule (1)–(2) and the tie rule (3), expected-profit maximization, and Assumptions 1 and 2 on $P$ and $b$. The source restricts prices to $[0,P(0)]$; a price above $P(0)$ sells nothing, so allowing every $p\ge0$ changes no payoff. Section 4 (p. 330) treats each capacity pair as a proper subgame.
