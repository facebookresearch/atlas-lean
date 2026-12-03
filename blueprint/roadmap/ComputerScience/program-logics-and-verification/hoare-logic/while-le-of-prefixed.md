# Least-fixed-point induction for total preconditions

For the guarded transformer

$$F(I) = \{s : (b(s) = \mathrm{false} \land Q(s)) \lor
  (b(s) = \mathrm{true} \land \operatorname{wp}(c, \mathbf{1}_I)(s))\},$$

where $\mathbf{1}_I$ is the membership predicate $t \mapsto t \in I$, every set of states $I$ with
$F(I) \subseteq I$ contains every state from which `while b c` terminates in a state satisfying
$Q$.
