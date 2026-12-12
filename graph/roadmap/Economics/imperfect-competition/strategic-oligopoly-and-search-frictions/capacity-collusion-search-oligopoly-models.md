# Capacity, Collusion, and Search Oligopoly Models

This page fixes three oligopoly models used by the theorems in this folder.

## Capacity-then-price duopoly

Inverse demand $P:[0,\infty)\to[0,\infty)$ has a choke quantity $X_0\gt 0$: on $[0,X_0)$ it is strictly decreasing, twice differentiable, and concave, and $P(X)=0$ for $X\ge X_0$. Write $D$ for demand, the inverse of $P$ on $(0,P(0))$, with $D(p)=0$ for $p\ge P(0)$. Capacity costs $b:[0,\infty)\to[0,\infty)$ satisfy $b(0)=0$, $b$ convex, increasing, and twice differentiable, and $0\lt b'(0)\lt P(0)$. Production up to capacity is costless.

1. In stage 1, firms $1,2$ choose capacities $\bar x_1,\bar x_2\ge0$ simultaneously, and both capacities become public.
2. In stage 2, firms choose prices $p_1,p_2\ge0$ simultaneously; mixed strategies are allowed. If $p_i\lt p_j$, firm $i$ sells $\min\{\bar x_i,D(p_i)\}$ and firm $j$ sells $\min\{\bar x_j,\max\{0,D(p_j)-\bar x_i\}\}$ (efficient rationing). If $p_1=p_2=p$, firm $i$ sells $\min\{\bar x_i,\max\{D(p)/2,\,D(p)-\bar x_j\}\}$.

Firm $i$ earns $p_i$ times its sales minus $b(\bar x_i)$. A *Cournot equilibrium with cost $b$* is a pair $(x^C_1,x^C_2)$ with $x^C_i\in\arg\max_{x\ge0}\big(xP(x+x^C_j)-b(x)\big)$ for $i\ne j$.

## Repeated quantity oligopoly with unobserved demand shocks

There are $n\ge2$ firms producing a homogeneous good in periods $t=0,1,2,\dots$. Firm $i$ chooses $q_{i,t}\in[0,\bar q]$ for a common output bound $\bar q\gt 0$, total output is $Q_t$, and the market price is $p_t=\theta_tP(Q_t)$, where $P$ is continuously differentiable with $P'\lt 0$ and $P\gt 0$ on $[0,n\bar q]$, where the shocks $\theta_t\ge0$ are i.i.d. with mean $1$ and a continuous distribution function $F$ with positive density on $(0,\infty)$. Each firm observes its own outputs and the price history, but neither rivals' outputs nor the shocks. Firm $i$ has cost $c_i(q_i)$, expected stage profit $\pi_i(q_i,q_{-i})=q_iP(Q)-c_i(q_i)$, and discount factor $\beta\in(0,1)$. The static Cournot equilibrium is $q^c$, with profits $\pi^c_i$.

A *trigger strategy profile* with collusive outputs $q^*$, trigger price $\bar p\gt 0$, and punishment length $T\ge2$ labels each period normal or reversionary. Play starts normal. In a normal period firm $i$ produces $q^*_i$; if the realized price satisfies $p_t\lt \bar p$, the next $T-1$ periods are reversionary, and otherwise the next period is normal. In a reversionary period firm $i$ produces $q^c_i$; after $T-1$ reversionary periods play returns to normal.

## Sequential consumer search

There are $n\ge1$ firms selling a homogeneous good at constant unit cost $c\ge0$; they set prices $p_1,\dots,p_n$ simultaneously. A unit mass of consumers each demand one unit, valued at $v\gt c$. Each consumer observes the price of one firm, drawn uniformly at random, at no cost; every further price observation costs $s\gt 0$, and earlier offers can be recalled. Consumers know the equilibrium prices but not which unvisited firm charges which price, and a firm's deviation does not change what consumers expect of the other firms. Consumers follow optimal sequential search rules and, when indifferent, stop searching and buy. An *equilibrium* is a price vector in which each firm's price maximizes its profit given these consumer rules.

## Depends on

- [Cournot duopoly equilibrium](../cournot-duopoly/is-cournot-nash.md)
- [Bertrand duopoly equilibrium](../bertrand-duopoly/is-bertrand-nash.md)

## Sources

- David M. Kreps and José A. Scheinkman, "Quantity Precommitment and Bertrand Competition Yield Cournot Outcomes", *The Bell Journal of Economics* 14(2):326–337, 1983, [doi:10.2307/3003636](https://doi.org/10.2307/3003636).
- Edward J. Green and Robert H. Porter, "Noncooperative Collusion under Imperfect Price Information", *Econometrica* 52(1):87–100, 1984, [doi:10.2307/1911462](https://doi.org/10.2307/1911462).
- Peter A. Diamond, "A model of price adjustment", *Journal of Economic Theory* 3(2):156–168, 1971, [doi:10.1016/0022-0531(71)90013-5](https://doi.org/10.1016/0022-0531(71)90013-5).
