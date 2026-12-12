# Aggregate productivity and endogenous network equilibrium

In the [supply-chain economy](supply-chain-economy-and-exogenous-network-equilibrium.md):

- *Aggregate productivity.* $A(G)$ is the maximum amount of the final good the economy can produce per unit of labor when only the pairs in $G$ can trade.
- *Feasibility.* A network $G$ is *feasible* if $\sum_{ij \in G}(c_{ij} + s_{ij}) \le A(G)L$.
- *Restrictions.* For $T \subseteq N$, $G|_T = \{ij \in G : i, j \in T\}$.
- *Endogenous network equilibrium.* This is a network $G$ together with an exogenous network equilibrium for $G$ in which no firm gains by changing its set of suppliers and customers, net of the fixed costs it pays.
- *Supermodularity.*
    - Aggregate productivity is *supermodular at the extensive margin* if $A(G_2 \cup \{ij\}) - A(G_2) \ge A(G_1 \cup \{ij\}) - A(G_1)$ whenever $G_1 \subseteq G_2$ and $ij \notin G_2$.
    - It is *supermodular at the intensive margin* if, whenever $G_1 \subseteq G_2$ and a productivity vector $A_i(I_i)$ is raised entrywise, $A(G_2)$ rises by at least as much as $A(G_1)$.

## Depends on

- [Supply-chain economy and exogenous network equilibrium](supply-chain-economy-and-exogenous-network-equilibrium.md)

## Proof depends on

None.

## Sources

- D. Acemoglu and A. Tahbaz-Salehi, "The macroeconomics of supply chain disruptions", *Review of Economic Studies*, 2025, <https://doi.org/10.1093/restud/rdae038>: Section 3.2 (Definition 2 and feasibility), Section 3.3 (Assumptions 1(a)–(b), equations (9)–(10)) and Section 4.1 (Definition 3). Locators are to the working paper of October 2023, whose text was read, by PDF page; the published numbering was not checked. Pages 12 and 15–17.
