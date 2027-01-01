# Agent-optimal slot-stable slot-outcomes

In the [agent–slot market](the-agent-slot-market-and-slot-stability.md), let the contract set $X$ be arbitrary and assume equality of agents and of branches is decidable. A finite slot-outcome $\tilde Y$ is *agent-optimal slot-stable* if and only if it is slot-stable and every agent weakly prefers it to every finite slot-stable slot-outcome.

Specifically, for every finite slot-stable slot-outcome $\tilde Z$ and every agent $i$, the holding of $i$ in $\tilde Y$ must equal its holding in $\tilde Z$ or rank strictly above it under $\tilde P_i$. The holding is the slot-contract naming $i$ if present, and the null contract otherwise. The comparison includes the slot, so for the same underlying contract the agent prefers the earlier slot.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, ["Matching with slot-specific priorities: Theory"](https://www.econometricsociety.org/publications/theoretical-economics/2016/05/18/Matching-with-slot-specific-priorities-theory/file/1839-15470-1-PB.pdf), Theoretical Economics 11 (2016), 683–710, footnote 6 (p. 685) and Section 3.1 (pp. 690–691, especially the paragraph after Lemma 2).
