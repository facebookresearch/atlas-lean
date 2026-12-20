# Ma’s characterization of the Core mechanism

In a finite housing market, each agent owns one distinct house and has a strict preference order over the houses. A mechanism assigns an allocation to each profile of reported orders. The Core mechanism returns the allocation selected by top trading cycles, which is the unique strict-core allocation for the reported profile.

**Theorem (Ma, Theorem 14.17).** The Core mechanism satisfies the following three properties, and any other mechanism satisfying all three agrees with it at every profile:

- **Pareto optimality:** At each profile, no alternative allocation gives every agent a house at least as good as its assigned house and gives some agent a strictly better house, according to the reported orders.
- **Individual rationality:** At each profile, every agent receives a house at least as good as its endowment according to its reported order.
- **Strategyproofness:** For each agent and any fixed reports of the other agents, reporting its true order gives it a house at least as good, according to that true order, as any alternative report would give it.

## Depends on

- [Shapley-Scarf housing markets](../housing-markets/shapley-scarf-housing-markets.md)
- [Top trading cycles gives the unique strict-core allocation](ttc-unique-strict-core.md)
- [Dominant-strategy incentive compatibility](../../mechanism-design/revelation-principle/is-dominant-strategy-incentive-compatibl.md)

## Sources

- F. Brandt, V. Conitzer, U. Endriss, J. Lang and A. D. Procaccia (eds.), *Handbook of Computational Social Choice*, Cambridge University Press, 2016, §14.3.1, pp. 346–347 (Pareto optimality and individual rationality), §14.3.2, p. 349 (the Core mechanism), and §14.3.3, p. 350 (strategyproofness and Theorem 14.17, Ma). <https://cgi.cse.unsw.edu.au/~haziz/comsoc.pdf>
