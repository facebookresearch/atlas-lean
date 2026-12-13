# Capacity-then-price duopoly model

In the capacity-then-price duopoly, inverse demand $P:[0,\infty)\to[0,\infty)$ has a choke quantity $X_0\gt 0$: on $[0,X_0)$ it is strictly decreasing, twice differentiable, and concave, and $P(X)=0$ for $X\ge X_0$. Write $D$ for demand, the inverse of $P$ on $(0,P(0))$, with $D(p)=0$ for $p\ge P(0)$. Capacity costs $b:[0,\infty)\to[0,\infty)$ satisfy $b(0)=0$, $b$ convex, increasing, and twice differentiable, and $0\lt b'(0)\lt P(0)$. Production up to capacity is costless. The game has two stages.

1. In stage 1, firms $1,2$ choose capacities $\bar x_1,\bar x_2\ge0$ simultaneously, and both capacities become public.
2. In stage 2, firms choose prices $p_1,p_2\ge0$ simultaneously; mixed strategies are allowed. If $p_i\lt p_j$, firm $i$ sells $\min\{\bar x_i,D(p_i)\}$ and firm $j$ sells $\min\{\bar x_j,\max\{0,D(p_j)-\bar x_i\}\}$ (efficient rationing). If $p_1=p_2=p$, firm $i$ sells $\min\{\bar x_i,\max\{D(p)/2,\,D(p)-\bar x_j\}\}$.

Firm $i$ earns $p_i$ times its sales minus $b(\bar x_i)$. A *Cournot equilibrium with cost $b$* is a pair $(x^C_1,x^C_2)$ with $x^C_i\in\arg\max_{x\ge0}\big(xP(x+x^C_j)-b(x)\big)$ for $i\ne j$.

## Sources

- David M. Kreps and José A. Scheinkman, "Quantity Precommitment and Bertrand Competition Yield Cournot Outcomes", *The Bell Journal of Economics* 14(2):326–337, 1983, [doi:10.2307/3003636](https://doi.org/10.2307/3003636).
