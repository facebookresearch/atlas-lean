# Bala–Goyal noncooperative network formation

When agents unilaterally pay for links that give access to others' information, strict Nash networks are the wheel or the empty network under one-way flow and the centre-sponsored star or the empty network under two-way flow.

**Setting.** There are $n\ge 3$ agents. Agent $i$ chooses $g_i\in\{0,1\}^{N\setminus\{i\}}$, with $g_{ij}=1$ meaning $i$ pays $c>0$ for a link to $j$; let $\mu_i(g)=\sum_j g_{ij}$. Under one-way flow, $i$ accesses $j$ if there is a directed path $i=j_0,j_1,\dots,j_m=j$ with $g_{j_{l}j_{l+1}}=1$; under two-way flow, access uses paths in the undirected graph $\bar g$ with $\bar g_{ij}=\max\{g_{ij},g_{ji}\}$. Let $N_i(g)$ be the number of agents $i$ accesses, including $i$, and $\Pi_i(g)=N_i(g)-c\,\mu_i(g)$. A strict Nash network is one in which each agent's link choice is its unique best response. The wheel is a directed cycle through all agents; the centre-sponsored star has one agent paying for links to all others.

**Theorem (Bala and Goyal 2000).** Assume $c\notin\{1,n-1\}$. Uniqueness is up to relabelling the agents.

1. One-way flow: if $c<1$ the wheel is the unique strict Nash network; if $1<c<n-1$ the strict Nash networks are exactly the wheel and the empty network; if $c>n-1$ the empty network is the unique strict Nash network.
2. Two-way flow: if $c<1$ the centre-sponsored star is the unique strict Nash network; if $c>1$ the empty network is the unique strict Nash network.

## Expansion

- Strictness rules out redundant links and indifference between targets, so every strict Nash network is minimally connected or empty.
- Under one-way flow, a connected strict Nash network must be a wheel since each agent sponsors exactly one link; compare $n-1$ accessed agents against cost $c$.
- Under two-way flow, a nonempty strict Nash network is a centre-sponsored star; a single link from the empty network gains $1$ at cost $c$, which decides the case $c<1$ versus $c>1$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Bala, V. and Goyal, S. (2000). A noncooperative model of network formation. Econometrica 68(5), 1181–1229. [doi:10.1111/1468-0262.00155](https://doi.org/10.1111/1468-0262.00155)
