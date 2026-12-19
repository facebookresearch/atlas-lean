# Slot assignments improve during the cumulative offer process

In the [cumulative offer process](cumulative-offer-process-with-slot-specific-priorities.md) for [slot-specific priorities](matching-with-slot-specific-priorities.md), say that slot $s$ of branch $b$ is *assigned* $c$ at step $\ell$ if the computation of $C_b(A^{\ell+1}_b)$ assigns $c$, possibly null, to $s$. Then for every slot $s$, the contract assigned to $s$ at a later step is weakly above, under the priority of $s$, the contract assigned at an earlier step.

## Depends on

- [Cumulative offer process with slot-specific priorities](cumulative-offer-process-with-slot-specific-priorities.md)

## Proof depends on

- [Adding contracts of a new agent improves every slot](adding-contracts-of-a-new-agent-improves-every-slot.md)

## Proof sketch

The available set of $b$ changes only when an agent $i$ proposes a contract $x$ to $b$. Then $A^{\ell+1}_b = A^\ell_b \cup \{x\}$, and branch $b$ holds $C_b(A^\ell_b)$ before the step.

- As $i$ proposes only when no branch holds a contract of $i$, no contract of $i$ in $A^\ell_b$ is in $C_b(A^\ell_b)$.
- Removing these contracts one at a time leaves every slot's assignment unchanged, by part 1 of [the slot comparison](adding-contracts-of-a-new-agent-improves-every-slot.md). Each removed contract stays unchosen as the assignments do not change.
- So the assignments for $A^\ell_b$ equal those for $Y = A^\ell_b \setminus X_i$. The set $A^{\ell+1}_b$ is $Y$ together with contracts of $i$. By part 2 of the slot comparison, every slot's assignment for $A^{\ell+1}_b$ is weakly above its assignment for $Y$.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Appendix, Lemmas A.2 and A.3 in the proof of Theorem A.1. <https://doi.org/10.3982/TE1839>
