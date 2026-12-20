# McAfee-Reny approximate surplus extraction

McAfee and Reny extended Crémer–McLean full extraction to continuous types: when no type's beliefs about others can be approximated by mixtures of beliefs of types bounded away from it, side bets on others' reports let a designer extract all informational rents up to any small amount.

**Setting.** There are $n\ge 2$ agents. Agent $i$ has types in a compact metric space $T_i$, and its beliefs are a continuous map $t_i\mapsto\pi_i(\cdot\mid t_i)$ into the probability measures on $T_{-i}=\prod_{j\ne i}T_j$ with the weak-star topology. Assume, for every $i$, every $t_i$ and every open neighborhood $V$ of $t_i$,

$$
\pi_i(\cdot\mid t_i)\notin\overline{\mathrm{co}}\,\{\pi_i(\cdot\mid s_i):s_i\in T_i\setminus V\},
$$

the weak-star closed convex hull. Assume utility is quasilinear in monetary payments. Fix a base mechanism with a Bayesian equilibrium in which type $t_i$ obtains finite interim payoff $U_i(t_i)\ge 0$, continuous in $t_i$. Collect the additional reports privately and do not disclose reports or side payments to the agents before all actions in the base mechanism are complete.

**Theorem (McAfee and Reny 1992).** Under these assumptions, for every $\varepsilon>0$ there are bounded measurable side payments $z_i:T_i\times T_{-i}\to\mathbb{R}$ such that the augmented mechanism, in which agents first report types, agent $i$ pays $z_i(\hat t_i,\hat t_{-i})$, and then the base mechanism is played, has a Bayesian equilibrium with truthful reports followed by the base equilibrium in which every type satisfies

$$
0\le U_i(t_i)-\int z_i(t_i,t_{-i})\,\pi_i(dt_{-i}\mid t_i)\le\varepsilon .
$$

**Remark.** With finitely many types the hypothesis is the [Cremer-McLean spanning condition](cremer-mclean-spanning-condition.md), under which rents can be extracted exactly.

## Depends on

- [Cremer-McLean spanning condition](cremer-mclean-spanning-condition.md)

## Proof depends on

None.

## Expansion

- Partition each $T_i$ into finitely many small cells on which $U_i$ varies by less than $\varepsilon/2$; the non-approximation hypothesis gives, by a separation argument, finitely many continuous bets that each cell's types weakly prefer to the bets designed for any distant cell.
- Combine these bets into a menu in which reporting a type in one's own cell is optimal up to the cell oscillation, and scale them so lying to distant cells costs more than any rent gain.
- Set the fixed part of each charge so that the expected payment of a reported cell approximately equals the rent of its types, leaving net rents in $[0,\varepsilon]$ while keeping truthful reporting a best response.

## Sources

- [McAfee and Reny, Correlated Information and Mechanism Design, Econometrica 60 (1992)](https://doi.org/10.2307/2951601)
