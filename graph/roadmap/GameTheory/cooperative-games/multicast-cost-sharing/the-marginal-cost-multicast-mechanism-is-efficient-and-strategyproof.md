# The marginal-cost multicast mechanism is efficient and strategyproof

Consider a [multicast cost-sharing problem](multicast-cost-sharing-problem.md) on a fixed tree with nonnegative link costs and finitely many receivers. At nonnegative reported values $u$, write $\mathrm{NW}_u(R) = \sum_{j \in R} u_j - c(R)$ for the net welfare of serving the set of receivers $R$, where $c(R)$ is the cost of the links used to serve it, $W(u)$ for its maximum over all sets, and $u^{j \to 0}$ for $u$ with $u_j$ replaced by $0$. A receiver's utility, at its true value, is that value minus its charge if it is served, and $0$ otherwise.

1. The net welfare is supermodular: for all sets of receivers $R$ and $S$, $\mathrm{NW}_u(R) + \mathrm{NW}_u(S) \le \mathrm{NW}_u(R \cup S) + \mathrm{NW}_u(R \cap S)$.
2. The union of two sets that maximize the net welfare maximizes it.
3. Exactly one set maximizes the net welfare and contains every set that maximizes it.
4. The marginal-cost mechanism serves that set, and its set of served receivers maximizes the net welfare at the reported values.
5. The charge of a served receiver $j$ is $u_j - (W(u) - W(u^{j \to 0}))$, and this amount is nonnegative (no positive transfers).
6. For every receiver, its charge if it is served, and $0$ otherwise, is its payment in the Vickrey–Clarke–Groves mechanism with Clarke pivot terms whose outcome is the largest welfare-maximizing set, whose agents are the receivers, each valuing a set at its reported value if it belongs to the set and at $0$ otherwise, and the network, valuing a set at minus its cost.
7. The mechanism is strategyproof: whatever the reports of the others, no receiver gets a higher utility, at its true value, by reporting another value.
8. It satisfies voluntary participation: a receiver reporting its true value gets a nonnegative utility.
9. It is not budget-balanced in general: for some problem and some reported values, the charges do not add up to the cost of serving the served receivers.

## Related topics

- [VCG with Clarke pivot payments is incentive compatible](../../mechanism-design/vickrey-clarke-groves-mechanisms/is-incentive-compatible-clarke.md): for finitely many agents and finitely many alternatives, a welfare-maximizing alternative rule with Groves payments and Clarke pivot terms is incentive compatible.

## Sources

- Herve Moulin and Scott Shenker, "Strategyproof Sharing of Submodular Costs: Budget Balance versus Efficiency", Economic Theory, 2001.
- Joan Feigenbaum, Christos H. Papadimitriou and Scott Shenker, "Sharing the Cost of Multicast Transmissions", Journal of Computer and System Sciences 63(1) (2001), 21–41; STOC 2000 version, §2.1 (p. 219) and §2.2 with Equation (1) (pp. 219–220). The source gives the budget deficit with no instance; the instance in item 9 is derived here.
- Joan Feigenbaum, Michael Schapira and Scott Shenker, "Distributed Algorithmic Mechanism Design", Algorithmic Game Theory, Cambridge University Press, 2007.
