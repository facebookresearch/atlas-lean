# Guarded transformer for total preconditions of a while loop

For a guard $b$, a body $c$ and
a postcondition $Q$, `whileStep b c Q` sends a set of states $I$ to

$$F(I) = \{s : (b(s) = \mathrm{false} \land Q(s)) \lor
  (b(s) = \mathrm{true} \land \operatorname{wp}(c, \mathbf{1}_I)(s))\},$$

where $\mathbf{1}_I$ is the membership predicate $t \mapsto t \in I$. In words: either the guard
is false and $Q$ holds, or the guard is true and some terminating run of $c$ from $s$ ends in $I$;
as IMP is deterministic, it is the only run. The map $F$ is monotone.
