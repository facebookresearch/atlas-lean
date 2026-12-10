# Slot-specific branch choice can fail unilateral substitutability and the law of aggregate demand

In [matching with slot-specific priorities](matching-with-slot-specific-priorities.md), the choice function of a branch need not be unilaterally substitutable, and need not satisfy the law of aggregate demand, in the sense of [the conditions on branch choice functions](conditions-on-branch-choice-functions-in-matching-with-contracts.md). In both examples there is one branch $b$ with two slots, $s^1$ before $s^2$, and two agents $i$ and $j$.

1. Let $i$ have contracts $x_1, x_2$ and $j$ a contract $y_2$, with priorities $x_1 \succ \emptyset$ at $s^1$ and $x_2 \succ y_2 \succ \emptyset$ at $s^2$. Then $C_b(\{x_2, y_2\}) = \{x_2\}$ but $C_b(\{x_1, x_2, y_2\}) = \{x_1, y_2\}$. With $Y = \{x_2\}$, $z = y_2$ and $z' = x_1$, this violates unilateral substitutability, although $i(z) = j \notin i(Y)$.
2. Let $i$ have contracts $x_1, x_2$ and $j$ a contract $y_1$, with priorities $x_1 \succ y_1 \succ \emptyset$ at $s^1$ and $x_2 \succ \emptyset$ at $s^2$. Then $C_b(\{x_2, y_1\}) = \{y_1, x_2\}$ has two contracts but $C_b(\{x_1, x_2, y_1\}) = \{x_1\}$ has one.

## Depends on

- [Matching with slot-specific priorities](matching-with-slot-specific-priorities.md)
- [Conditions on branch choice functions in matching with contracts](conditions-on-branch-choice-functions-in-matching-with-contracts.md)

## Proof depends on

None beyond the statement prerequisites.

Compute the choices slot by slot.

1. From $\{x_2, y_2\}$, slot $s^1$ finds no contract above its null contract and stays empty, and $s^2$ takes $x_2$. From $\{x_1, x_2, y_2\}$, $s^1$ takes $x_1$. This removes agent $i$, so $s^2$ chooses from $\{y_2\}$ and takes it.
2. From $\{x_2, y_1\}$, $s^1$ takes $y_1$, removing $j$, and $s^2$ takes $x_2$. From $\{x_1, x_2, y_1\}$, $s^1$ takes $x_1$. This removes $i$, so $s^2$ chooses from $\{y_1\}$, which it ranks below its null contract, and stays empty.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Section 2.2, Examples 1 and 2. <https://doi.org/10.3982/TE1839>
