# Group strategy-proof direct mechanism

In [matching with slot-specific priorities](../slot-specific-priorities/matching-with-slot-specific-priorities.md), a direct mechanism maps each profile of agents' preferences, the slots' priorities and precedence orders held fixed, to an outcome.

A direct mechanism $\varphi$ is *group strategy-proof* if no set $I'$ of agents and reports $\bar P_{I'} \ne P_{I'}$ make every member of $I'$ strictly better off.

An agent $i$ compares two outcomes by its own contract in them: the contract of $i$ in the outcome, if there is one, and the null contract $\emptyset_i$ otherwise. An outcome has at most one contract per agent.

In full: there are no profile $P$ of true preferences, nonempty set $I'$ of agents and joint report $\bar P_{I'}=(\bar P_i)_{i\in I'}$, different from $P_{I'}=(P_i)_{i\in I'}$ for at least one member, such that every $i\in I'$ strictly prefers, under its true order $P_i$, its contract in $\varphi(\bar P_{I'},P_{-I'})$ to its contract in $\varphi(P)$. In the profile $(\bar P_{I'},P_{-I'})$ every member $i$ of $I'$ reports $\bar P_i$, and every agent $j$ outside $I'$ reports $P_j$.

All members have to gain strictly. The condition that excludes joint reports from which no member loses and at least one gains is a different one.

## Depends on

- [Matching with slot-specific priorities](../slot-specific-priorities/matching-with-slot-specific-priorities.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Sections 3.2 and 3.4 (Definition 6). <https://doi.org/10.3982/TE1839>
