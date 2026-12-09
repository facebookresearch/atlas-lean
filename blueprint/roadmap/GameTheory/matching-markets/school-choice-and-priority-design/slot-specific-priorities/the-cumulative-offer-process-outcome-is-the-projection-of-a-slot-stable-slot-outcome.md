# The cumulative offer process outcome is the projection of a slot-stable slot-outcome

In [matching with slot-specific priorities](matching-with-slot-specific-priorities.md), let $Y$ be the outcome of the [cumulative offer process](cumulative-offer-process-with-slot-specific-priorities.md) for some proposal order. Let $\tilde Y$ consist of the slot-contracts $\langle y; s \rangle$ such that the computation of $C_{b(y)}(Y)$ assigns $y$ to $s$. Then $\tilde Y$ is [slot-stable](the-agent-slot-market-and-slot-stability.md) and $\varpi(\tilde Y) = Y$. In particular, $Y$ is stable.

## Depends on

- [Cumulative offer process with slot-specific priorities](cumulative-offer-process-with-slot-specific-priorities.md)
- [The agent–slot market and slot-stability](the-agent-slot-market-and-slot-stability.md)

## Proof depends on

- [Adding contracts of a new agent improves every slot](adding-contracts-of-a-new-agent-improves-every-slot.md)
- [Slot assignments improve during the cumulative offer process](slot-assignments-improve-during-the-cumulative-offer-process.md)
- [Slot-stable slot-outcomes project to stable outcomes](slot-stable-slot-outcomes-project-to-stable-outcomes.md)

Let $A_b$ be the final available sets, so that $Y_b = C_b(A_b)$.

- Removing the rejected contracts one at a time leaves the slot assignments unchanged. So the slots are assigned the same contracts in the computations of $C_b(A_b)$ and of $C_b(Y_b)$, and these final assignments are the assignments at the last step.
- An agent proposes only when no branch holds one of its contracts. So at every step each agent has at most one held contract, and $Y$ is an outcome.
- Hence $\varpi(\tilde Y) = Y$, and every agent and slot has at most one slot-contract in $\tilde Y$.
- Agents propose only acceptable contracts, and a slot takes only contracts it ranks above its null contract, so individual rationality holds.

*No slot-block.* Suppose $\langle z; s \rangle$ slot-blocks $\tilde Y$, with $i = i(z)$ and $b = b(z)$.

- If $z \in Y$, then $\langle z; s' \rangle \in \tilde Y$ with $s \triangleleft_b s'$. In the computation of $C_b(Y_b)$, $z$ is available at $s$, and $s$ took a contract it ranks above $z$, against the slot-block.
- So $z \notin Y$, and $i$ prefers $z$ to its final contract, or has none. As agents propose in order of preference, $i$ proposed $z$ at some step $\ell_0$, and $z \in A_b$ from then on.
- By the improvement of slot assignments, $s$ is assigned at every step a contract weakly below its final one, hence strictly below $z$.
- So at every step from $\ell_0$ on, $z$ is not available at $s$, or is taken by a slot before $s$; otherwise $s$ would take $z$ or something better. Either way, some contract of $i$ is held by $b$ at the end of every step from $\ell_0$ on.
- Then $i$ never proposes again after step $\ell_0$, and at the end $b$ holds a contract of $i$. This contract is $z$ or one $i$ proposed before $z$, so $i$ weakly prefers it to $z$. As $z \notin Y$, $i$ strictly prefers $Y_i$ to $z$, against the slot-block.

So $\tilde Y$ is slot-stable, and $Y = \varpi(\tilde Y)$ is stable.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Section 3.2, the first part of Theorem 1, and Appendix, Lemma A.4 and the proof of Theorem 1. <https://doi.org/10.3982/TE1839>
