# The cumulative offer process can miss an existing agent-optimal stable outcome

In [matching with slot-specific priorities](matching-with-slot-specific-priorities.md), take one branch $b$ with slots $s^1$ before $s^2$, and three agents.

- Agent $i$ has contracts $x_0, x^*, x_1$, ranked in this order.
- Agent $j$ has contracts $y_0, y^*, y_1$, ranked in this order.
- Agent $k$ has contracts $z_0, z_1$, ranked in this order.
- All contracts are acceptable.

The slot priorities, from best to worst, are:

$$\Pi^{s^1}:\ y_1, z_1, x_0, y_0, z_0, \emptyset, \qquad \Pi^{s^2}:\ x^*, y^*, x_0, x_1, y_0, y_1, z_0, z_1, \emptyset.$$

Then:

- the stable outcomes are exactly $Y = \{x_0, y_1\}$ and $Y'' = \{x^*, y_1\}$;
- $Y$ is the agent-optimal stable outcome (it is stable and every agent weakly prefers it to every stable outcome);
- for every proposal order, the outcome of the [cumulative offer process](cumulative-offer-process-with-slot-specific-priorities.md) is $Y''$, which every agent weakly prefers $Y$ to and agent $i$ strictly prefers $Y$ to.

## Depends on

- [Matching with slot-specific priorities](matching-with-slot-specific-priorities.md)
- [Cumulative offer process with slot-specific priorities](cumulative-offer-process-with-slot-specific-priorities.md)

## Proof depends on

- [The agent–slot market and slot-stability](the-agent-slot-market-and-slot-stability.md)
- [Slot-stable slot-outcomes project to stable outcomes](slot-stable-slot-outcomes-project-to-stable-outcomes.md)
- [The cumulative offer process outcome is the projection of a slot-stable slot-outcome](the-cumulative-offer-process-outcome-is-the-projection-of-a-slot-stable-slot-outcome.md)

A stable outcome $W$ has at most two contracts, as $b$ has two slots. A set $Z$ blocks $W$ when $Z = C_b(W \cup Z) \ne C_b(W)$ and every agent of $Z$ chooses its $Z$-contract from $W \cup Z$. Below, each block adds a single contract of an agent, which is that agent's choice whenever it is preferred to the agent's contract in $W$.

*Stable outcomes contain $y_1$.*

- If $W_j \in \{y_0, y^*\}$ and $k$ is unmatched, then $z_1 \notin W$ and $y_1 \notin W$, so $s^1$ takes $z_1$ from $W \cup \{z_1\}$ and the choice blocks $W$.
- If $W_j \in \{y_0, y^*\}$ and $k$ is matched, then $W = \{W_j, W_k\}$, and adding $x^*$ gives a block. If $W_k = z_1$, or $W_j = y^*$, then $s^1$ takes $W_k$ and $s^2$ takes $x^*$. If $W_j = y_0$ and $W_k = z_0$, then $s^1$ takes $y_0$ and $s^2$ takes $x^*$.
- So $W_j \in \{y_1, \text{none}\}$. If $j$ is unmatched, adding $y_1$ gives a block, as $s^1$ takes it. Hence $y_1 \in W$, and $s^1$ takes $y_1$ in every computation involving $W$.

*The other contract.*

- If $W = \{y_1, z\}$ with $z$ a contract of $k$, adding $x^*$ gives the block $\{y_1, x^*\}$.
- If $W = \{y_1\}$ or $W = \{y_1, x_1\}$, adding $x^*$ again gives the block $\{y_1, x^*\}$.
- So $W$ is $Y$ or $Y''$.

*$Y$ is stable.* $C_b(Y)$ gives $y_1$ to $s^1$ and $x_0$ to $s^2$. Suppose $Z$ blocks $Y$.

- New contracts of $Z$ are strictly preferred by their agents, so they are among $y_0, y^*, z_0, z_1$.
- In the computation of $C_b(Y \cup Z)$, slot $s^1$ takes $y_1$. So $j$'s contract in the choice is $y_1$, and $y_0, y^* \notin Z$.
- Then $s^2$ takes $x_0$ over $z_0$ and $z_1$. So $C_b(Y \cup Z) = Y$, a contradiction.

*$Y''$ is stable.* The slot-outcome $\{\langle y_1; s^1 \rangle, \langle x^*; s^2 \rangle\}$ gives each slot its top contract, so it has no slot-block. It is slot-stable and projects to $Y''$.

*Agent-optimality.* Every stable outcome gives $j$ the contract $y_1$ and leaves $k$ unmatched. $Y$ gives $i$ its top contract, so every agent weakly prefers $Y$ to $Y''$.

*The cumulative offer process.* The slot-outcomes projecting to $Y$ have slot-blocks.

- With $y_1$ at $s^2$ and $x_0$ at $s^1$, the slot-block is $\langle y_1; s^1 \rangle$.
- With $y_1$ at $s^1$ and $x_0$ at $s^2$, the slot-block is $\langle y^*; s^2 \rangle$.

The outcome of the process is a stable outcome that projects from a slot-stable slot-outcome, so it is $Y''$.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Section 3.3, Example 4. <https://doi.org/10.3982/TE1839>
