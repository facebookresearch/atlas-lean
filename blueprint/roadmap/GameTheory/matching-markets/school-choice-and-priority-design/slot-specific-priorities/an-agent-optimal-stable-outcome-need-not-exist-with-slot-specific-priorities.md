# An agent-optimal stable outcome need not exist with slot-specific priorities

In [matching with slot-specific priorities](matching-with-slot-specific-priorities.md), an outcome is *agent-optimal stable* if it is stable and every agent weakly prefers it to every stable outcome. Take one branch $b$ with slots $s^1$ before $s^2$, and three agents $i, j, k$ with contracts $x_0, x_1$, $y_0, y_1$ and $z_0, z_1$, where each agent prefers its contract with index $0$ to its contract with index $1$, and both to being unmatched. The slot priorities, from best to worst, are:

$$\Pi^{s^1}:\ x_1, y_1, z_1, x_0, y_0, z_0, \emptyset, \qquad \Pi^{s^2}:\ x_0, x_1, y_0, y_1, z_0, z_1, \emptyset.$$

Then:

1. $Y = \{x_0, y_1\}$ and $Y' = \{x_1, y_0\}$ are stable. Agent $i$ prefers $Y$ and agent $j$ prefers $Y'$, so there is no agent-optimal stable outcome.
2. $Y$ is the projection of a [slot-stable](the-agent-slot-market-and-slot-stability.md) slot-outcome, but $Y'$ is not. Hence the [cumulative offer process](cumulative-offer-process-with-slot-specific-priorities.md) does not end at $Y'$ for any proposal order.

## Depends on

- [Matching with slot-specific priorities](matching-with-slot-specific-priorities.md)
- [The agent–slot market and slot-stability](the-agent-slot-market-and-slot-stability.md)
- [Cumulative offer process with slot-specific priorities](cumulative-offer-process-with-slot-specific-priorities.md)

## Proof depends on

- [Slot-stable slot-outcomes project to stable outcomes](slot-stable-slot-outcomes-project-to-stable-outcomes.md)
- [The cumulative offer process outcome is the projection of a slot-stable slot-outcome](the-cumulative-offer-process-outcome-is-the-projection-of-a-slot-stable-slot-outcome.md)

*$Y$.* The slot-outcome $\{\langle y_1; s^1 \rangle, \langle x_0; s^2 \rangle\}$ is individually rational. It has no slot-block:

- the only contract $s^1$ ranks above $y_1$ is $x_1$, and $i$ prefers $\langle x_0; s^2 \rangle$ to every slot-contract with $x_1$;
- $s^2$ ranks nothing above $x_0$.

So it is slot-stable, and its projection $Y$ is stable.

*$Y'$.* $C_b(\{x_1, y_0\})$ gives $x_1$ to $s^1$ and $y_0$ to $s^2$, so $Y'$ is individually rational. Suppose a set $Z \ne C_b(Y')$ blocks $Y'$.

- Every contract of $Z$ outside $Y'$ is strictly preferred by its agent to its contract in $Y'$, so it is $x_0$, $z_0$ or $z_1$.
- In the computation of $C_b(Y' \cup Z)$, slot $s^1$ takes $x_1$, its top contract. So the choice contains $x_1$, which requires $x_0 \notin Z$, as $i$ must choose its contract in $Z$.
- Then $s^2$ chooses among $y_0$, $z_0$ and $z_1$, and takes $y_0$. So $C_b(Y' \cup Z) = Y' = C_b(Y')$, a contradiction.

*No agent-optimal outcome.* An agent-optimal stable outcome would give $i$ the contract $x_0$ and $j$ the contract $y_0$, so with two slots it would be $\{x_0, y_0\}$. But $C_b(\{x_0, y_0, z_1\}) = \{z_1, x_0\}$, and $k$ chooses $z_1$ from $\{z_1\}$, so $\{z_1, x_0\}$ blocks $\{x_0, y_0\}$.

*$Y'$ is not a projection.* The slot-outcomes projecting to $Y'$ put $x_1, y_0$ at $s^1, s^2$ or at $s^2, s^1$. In both, $\langle x_0; s^2 \rangle$ is a slot-block: $i$ prefers $x_0$ to $x_1$, and $s^2$ ranks $x_0$ above $x_1$ and $y_0$. The outcome of the cumulative offer process is a projection of a slot-stable slot-outcome, so it is not $Y'$.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Section 3.3, Example 3. <https://doi.org/10.3982/TE1839>
