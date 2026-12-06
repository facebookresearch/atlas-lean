# Total preconditions of a while loop as a least fixed point

The set of states from which
`while b c` terminates in a state satisfying $Q$ is the least fixed point of the guarded transformer

$$F(I) = \{s : (b(s) = \mathrm{false} \land Q(s)) \lor
  (b(s) = \mathrm{true} \land \operatorname{wp}(c, \mathbf{1}_I)(s))\},$$

where $\mathbf{1}_I$ is the membership predicate $t \mapsto t \in I$.
