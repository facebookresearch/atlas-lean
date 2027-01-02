# Bramoullé–Kranton public goods in networks

When each agent's benefit depends on its own plus its neighbours' contributions to a local public good, specialised equilibria correspond exactly to maximal independent sets of the network, and only specialised equilibria can be stable.

**Setting.** Let $g$ be a simple undirected graph on $N=\{1,\dots,n\}$ with neighbourhoods $N_i$. Agent $i$ chooses $e_i\ge 0$ and receives

$$
U_i(e)=b\Big(e_i+\sum_{j\in N_i}e_j\Big)-c\,e_i ,
$$

where $c>0$ and $b:[0,\infty)\to\mathbb R$ is differentiable, strictly increasing and strictly concave with $b'(0)>c>\lim_{y\to\infty}b'(y)$. Let $e^*>0$ solve $b'(e^*)=c$. The best response is $f_i(e)=\max\{0,e^*-\sum_{j\in N_i}e_j\}$. A profile is specialised if every $e_i\in\{0,e^*\}$; agents with $e_i=e^*$ are specialists. A Nash equilibrium $e$ is stable if there is $\rho>0$ such that for every perturbation $\varepsilon$ with $|\varepsilon_i|\le\rho$ and $e+\varepsilon\ge 0$, the iteration $e^{(0)}=e+\varepsilon$, $e^{(t+1)}=f(e^{(t)})$ converges to $e$.

**Theorem (Bramoullé and Kranton 2007).**

1. A specialised profile is a Nash equilibrium if and only if its set of specialists is a maximal independent set of $g$; in particular every graph has a specialised equilibrium.
2. An equilibrium is stable if and only if it is specialised and every non-specialist is linked to at least two specialists. Hence no non-specialised equilibrium is stable.

## Expansion

- Characterise equilibria by $e_i=e^*-\sum_{j\in N_i}e_j$ when $e_i>0$ and $\sum_{j\in N_i}e_j\ge e^*$ when $e_i=0$.
- For specialised profiles, independence of the specialist set is the condition for specialists, and maximality is the condition for non-specialists.
- For stability, linearise $f$ around $e$: a non-specialised equilibrium admits a perturbation along active agents that is not damped, while a non-specialist with exactly one specialist neighbour can be pushed into activity.
- When every non-specialist has two specialist neighbours, after a small perturbation non-specialists are at zero after one step and specialists are back at $e^*$ after two. On a path of three agents, $(e^*,0,e^*)$ perturbed to $(e^*,\varepsilon,e^*)$ goes to $(e^*-\varepsilon,0,e^*-\varepsilon)$ and then returns.

## Depends on

None.

## Proof depends on

None.

## Sources

- Bramoullé, Y. and Kranton, R. (2007). Public goods in networks. Journal of Economic Theory 135(1), 478–494. [doi:10.1016/j.jet.2006.06.006](https://doi.org/10.1016/j.jet.2006.06.006)
