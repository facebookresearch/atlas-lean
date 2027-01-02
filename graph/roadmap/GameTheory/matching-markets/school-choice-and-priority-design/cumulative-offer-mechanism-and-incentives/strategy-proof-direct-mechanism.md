# Strategy-proof direct mechanism

In [matching with slot-specific priorities](../slot-specific-priorities/matching-with-slot-specific-priorities.md), a direct mechanism maps each profile of agents' preferences, the slots' priorities and precedence orders held fixed, to an outcome.

A direct mechanism $\varphi$ is *strategy-proof* if no agent $i$, profile $P$ and report $\bar P_i \ne P_i$ give $\varphi(\bar P_i, P_{-i})$ an outcome that $i$ strictly prefers, under $P_i$, to $\varphi(P)$.

An agent $i$ compares two outcomes by its own contract in them: the contract of $i$ in the outcome, if there is one, and the null contract $\emptyset_i$ otherwise. An outcome has at most one contract per agent.

In full: for every profile $P$ of true preferences, every agent $i$ and every order $\bar P_i\ne P_i$ over $X_i\cup\{\emptyset_i\}$, agent $i$ does not strictly prefer, under the true order $P_i$, its contract in $\varphi(\bar P_i,P_{-i})$ to its contract in $\varphi(P)$. In the profile $(\bar P_i,P_{-i})$ agent $i$ reports $\bar P_i$, and every other agent $j$ reports $P_j$.

## Depends on

- [Matching with slot-specific priorities](../slot-specific-priorities/matching-with-slot-specific-priorities.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Sections 3.2 and 3.4 (Definition 6). <https://doi.org/10.3982/TE1839>
