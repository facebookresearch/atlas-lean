# Slot-specific branch choice can fail unilateral substitutability and the law of aggregate demand

In [matching with slot-specific priorities](matching-with-slot-specific-priorities.md), the choice function of a branch need not be [unilaterally substitutable](unilateral-substitutability.md), and need not satisfy the [law of aggregate demand](branch-aggregate-demand.md). In both examples there is one branch $b$ with two slots, $s^1$ before $s^2$, and two agents $i$ and $j$.

1. Let $i$ have contracts $x_1, x_2$ and $j$ a contract $y_2$. There are slot priorities in which $s^1$ ranks $x_1$ above $\emptyset$ and $\emptyset$ above $x_2$ and $y_2$, and $s^2$ ranks $x_2$ above $y_2$, $y_2$ above $\emptyset$ and $\emptyset$ above $x_1$, and for them $C_b(\{x_2, y_2\}) = \{x_2\}$ but $C_b(\{x_1, x_2, y_2\}) = \{x_1, y_2\}$. With $Y = \{x_2\}$, $z = y_2$ and $z' = x_1$, this violates unilateral substitutability, although $i(z) = j \notin i(Y)$.
2. Let $i$ have contracts $x_1, x_2$ and $j$ a contract $y_1$. There are slot priorities in which $s^1$ ranks $x_1$ above $y_1$, $y_1$ above $\emptyset$ and $\emptyset$ above $x_2$, and $s^2$ ranks $x_2$ above $\emptyset$ and $\emptyset$ above $x_1$ and $y_1$, and for them $C_b(\{x_2, y_1\}) = \{y_1, x_2\}$ has two contracts but $C_b(\{x_1, x_2, y_1\}) = \{x_1\}$ has one.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Section 2.2, Examples 1 and 2. <https://doi.org/10.3982/TE1839>
