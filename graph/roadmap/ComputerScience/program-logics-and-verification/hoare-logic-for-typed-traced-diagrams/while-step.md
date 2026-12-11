# Guarded liberal while transformer

For an IMP guard $b$, a body $c$ and a postcondition $Q$,
this is the monotone transformer $F$ on sets of states, ordered by inclusion, given by

$$F(I) = \{s : (b(s) = \mathrm{false} \Rightarrow Q(s)) \land
  (b(s) = \mathrm{true} \Rightarrow \operatorname{wlp}(c, \mathbf{1}_I)(s))\},$$

where $\mathbf{1}_I$ is the membership predicate $t \mapsto t \in I$, not a numeric indicator.
So a state $s$ lies in $F(I)$ when, if the guard is false at $s$, the postcondition $Q$ holds at
$s$, and, if the guard is true at $s$, every terminating run of the body $c$ from $s$ ends in a
state of $I$.
