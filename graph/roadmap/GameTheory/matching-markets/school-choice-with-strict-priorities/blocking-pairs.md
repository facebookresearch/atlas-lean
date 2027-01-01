# Blocking pairs: waste and justified envy

In the [school-choice model](school-choice-model.md) with finitely many students, let $\mu$ be any assignment respecting capacities. Schools rank every student above an empty seat. A student $s$ and a school $c$ form a [blocking pair](../stable-matching-mechanisms-and-incentives/blocks.md) if and only if $s$ prefers $c$ to $\mu(s)$ and at least one of the following holds:

- **Waste:** the number of students on the roster $\mu(c)$ is less than the capacity $q_c$.
- **Justified envy:** some student $t \in \mu(c)$ has lower priority than $s$ at $c$.

Both terms include the strict preference $c \succ_s \mu(s)$. In particular, a vacancy that nobody prefers to their assignment is not waste. A school of capacity zero has neither a vacancy nor an incumbent.
