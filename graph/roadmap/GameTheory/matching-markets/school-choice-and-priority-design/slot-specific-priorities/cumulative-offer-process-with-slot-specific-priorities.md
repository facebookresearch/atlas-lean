# Cumulative offer process with slot-specific priorities

In [matching with slot-specific priorities](matching-with-slot-specific-priorities.md), fix a *proposal order*: a rule that, at each step, selects one agent among those for whom no branch currently holds a contract and who still have an acceptable contract not yet rejected. The *cumulative offer process* for that order runs in steps $\ell = 1, 2, \dots$, each branch $b$ keeping the set $A^\ell_b$ of all contracts offered to it before step $\ell$ ($A^1_b = \emptyset$). In step $\ell$ the agent selected by the proposal order proposes his most preferred acceptable contract $x^\ell$ that has not yet been rejected; branch $b(x^\ell)$ holds $C_{b(x^\ell)}(A^\ell_{b(x^\ell)} \cup \{x^\ell\})$ and rejects the rest of that set, the other branches keep what they held, and $A^{\ell+1}_{b(x^\ell)} = A^\ell_{b(x^\ell)} \cup \{x^\ell\}$. The process stops when no agent can be selected, that is, when every agent with no held contract has proposed all his acceptable contracts; its outcome is the set of contracts then held.

For a fixed proposal order, the *cumulative offer mechanism* maps each profile of agents' preferences, the slots' priorities and precedence orders held fixed, to the outcome of the process run with that order.

Here a proposal order selects the agent from the list of the proposals made so far and the set of the agents that may propose, and the process is run for as many steps as there are contracts, a step at which no agent can be selected leaving the offers unchanged.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Sections 3.2 and 3.4 (Definition 6). <https://doi.org/10.3982/TE1839> The fixed proposal order is introduced here: the source states the process without fixing the order in which the agents propose.
