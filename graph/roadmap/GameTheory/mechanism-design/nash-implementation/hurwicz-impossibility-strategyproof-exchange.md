# Hurwicz's impossibility theorem for strategy-proof exchange

Consider an exchange economy with two agents and two goods. Agent $i\in\{1,2\}$ has an endowment $\omega^i\in\mathbb{R}^2_{++}$, and $\omega=\omega^1+\omega^2$. The set of feasible allocations is

$$Z=\{(z^1,z^2)\in\mathbb{R}^2_+\times\mathbb{R}^2_+ : z^1+z^2=\omega\}.$$

Let $\mathcal{C}$ be the set of classical preferences on $\mathbb{R}^2_+$: orderings that are continuous, strictly monotone (if $x\ge y$ componentwise and $x\ne y$, then $x$ is strictly preferred to $y$) and strictly convex. An allocation rule is a map $\phi\colon\mathcal{C}\times\mathcal{C}\to Z$, written $\phi(R)=(\phi^1(R),\phi^2(R))$. Consider the properties:

- *Strategy-proofness*: for each agent $i$, all $R\in\mathcal{C}\times\mathcal{C}$ and all $R_i'\in\mathcal{C}$, $\phi^i(R)\,R_i\,\phi^i(R_i',R_{-i})$.
- *Pareto efficiency*: for every $R$, no feasible allocation $z\in Z$ satisfies $z^i\,R_i\,\phi^i(R)$ for both agents with strict preference for at least one.
- *Individual rationality*: for every $R$ and each agent $i$, $\phi^i(R)\,R_i\,\omega^i$.

Then no allocation rule is simultaneously strategy-proof, Pareto efficient and individually rational.

## Remarks

Restricting a rule defined on a larger domain of preference profiles that contains $\mathcal{C}\times\mathcal{C}$ preserves all three properties, so no such rule exists on a larger domain either. Serizawa (2002) extends the impossibility to pure exchange economies with any finite number of agents and goods, on the class of classical, homothetic and smooth preferences.

## Expansion

1. For a profile $R$, efficiency and individual rationality place $\phi(R)$ on the contract curve inside the lens of allocations both agents weakly prefer to the endowment, the core of the Edgeworth box.
2. Choose a profile at which the core is a nondegenerate arc and consider the position of $\phi(R)$ on it.
3. If $\phi(R)$ is not agent 1's most preferred core allocation, construct a classical report $R_1'$ whose indifference curve through $\omega^1$ cuts the true core so that every efficient and individually rational allocation at $(R_1',R_2)$ is strictly better for agent 1 under $R_1$ than $\phi(R)$; strategy-proofness then fails for agent 1.
4. Symmetrically, if $\phi(R)$ is not agent 2's most preferred core allocation, agent 2 has a profitable misreport.
5. Since the two endpoints of a nondegenerate core arc differ, no allocation can be both agents' most preferred core allocation, a contradiction.

## Depends on

- [Pure exchange economy](../../../Economics/general-equilibrium/first-welfare-theorem/exchange-economy.md)

## Sources

- Leonid Hurwicz, "On Informationally Decentralized Systems", in C. B. McGuire and R. Radner (eds.), *Decision and Organization*, North-Holland, Amsterdam, 1972, pp. 297–336.
- Shigehiro Serizawa, "Inefficiency of Strategy-Proof Rules for Pure Exchange Economies", *Journal of Economic Theory* 106(2):219–241, 2002, [doi:10.1006/jeth.2002.2940](https://doi.org/10.1006/jeth.2002.2940), for the extension to any finite number of agents and goods.
