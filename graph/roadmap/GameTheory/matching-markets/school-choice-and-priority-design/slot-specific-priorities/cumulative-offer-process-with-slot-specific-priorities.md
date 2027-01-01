# Cumulative offer process with slot-specific priorities

In [matching with slot-specific priorities](matching-with-slot-specific-priorities.md), fix a *proposal order*: a rule that, at each step, selects one agent among those for whom no branch currently holds a contract and who still have an acceptable contract not yet rejected. The *cumulative offer process* for that order runs in steps $\ell = 1, 2, \dots$, each branch $b$ keeping the set $A^\ell_b$ of all contracts offered to it before step $\ell$ ($A^1_b = \emptyset$). In step $\ell$ the agent selected by the proposal order proposes his most preferred acceptable contract $x^\ell$ that has not yet been rejected; branch $b(x^\ell)$ holds $C_{b(x^\ell)}(A^\ell_{b(x^\ell)} \cup \{x^\ell\})$ and rejects the rest of that set, the other branches keep what they held, and $A^{\ell+1}_{b(x^\ell)} = A^\ell_{b(x^\ell)} \cup \{x^\ell\}$. The process stops when no agent can be selected, that is, when every agent with no held contract has proposed all his acceptable contracts; its outcome is the set of contracts then held.

## Depends on

- [Matching with slot-specific priorities](matching-with-slot-specific-priorities.md)

## Proof depends on

None: a definition has no proof.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Sections 3.2 and 3.4 (Definition 6). <https://doi.org/10.3982/TE1839>
