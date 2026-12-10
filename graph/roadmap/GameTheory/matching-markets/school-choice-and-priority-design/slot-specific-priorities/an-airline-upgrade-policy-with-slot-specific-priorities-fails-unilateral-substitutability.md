# An airline upgrade policy with slot-specific priorities fails unilateral substitutability

In [matching with slot-specific priorities](matching-with-slot-specific-priorities.md), let the branch be a business class with two upgrade slots. Slot $s^1$ accepts only cash upgrades. Slot $s^2$ accepts cash and miles upgrades but ranks cash first. Ties between customers are broken by frequent-flyer status, and $s^1$ has precedence over $s^2$.

Take customers $i$ and $j$, where $i$ has higher status, and the contracts $i_\$$ (a cash upgrade for $i$), $i_m$ and $j_m$ (miles upgrades for $i$ and $j$). The priorities are

$$\Pi^{s^1}:\ i_\$, \emptyset, \qquad \Pi^{s^2}:\ i_\$, i_m, j_m, \emptyset.$$

Then $C_b(\{i_m, j_m\}) = \{i_m\}$, while $C_b(\{i_\$, i_m, j_m\}) = \{i_\$, j_m\}$. With $Y = \{i_m\}$, $z = j_m$ and $z' = i_\$$, this violates unilateral substitutability in the sense of [the conditions on branch choice functions](conditions-on-branch-choice-functions-in-matching-with-contracts.md), although $i(z) = j \notin i(Y)$.

## Depends on

- [Matching with slot-specific priorities](matching-with-slot-specific-priorities.md)
- [Conditions on branch choice functions in matching with contracts](conditions-on-branch-choice-functions-in-matching-with-contracts.md)

## Proof depends on

None beyond the statement prerequisites.

From $\{i_m, j_m\}$, slot $s^1$ finds no cash contract and stays empty, and $s^2$ takes $i_m$. From $\{i_\$, i_m, j_m\}$, $s^1$ takes $i_\$$. This removes $i$, so $s^2$ chooses from $\{j_m\}$ and takes it.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Section 4, Example 5. <https://doi.org/10.3982/TE1839>
