# Categorical feedback gives the guarded while step

For every IMP guard $b$, body $c$ and
postcondition $Q$, the generic hidden-state safety transformer of the categorical loop body of
$\mathrm{while}\ b\ c$ for $Q$ equals the guarded liberal while transformer $F$ (`whileStep`): for
every set of states $I$,

$$F(I) = \{s : (b(s) = \mathrm{false} \Rightarrow Q(s)) \land
  (b(s) = \mathrm{true} \Rightarrow \operatorname{wlp}(c, \mathbf{1}_I)(s))\},$$

where $\mathbf{1}_I$ is the membership predicate $t \mapsto t \in I$. If the guard is false, the
state must satisfy $Q$; if the guard is true, every terminating run of the body must end in $I$.
The loop body exits with the unchanged state when $b$ is false and continues through the command
relation of $c$ when $b$ is true.
