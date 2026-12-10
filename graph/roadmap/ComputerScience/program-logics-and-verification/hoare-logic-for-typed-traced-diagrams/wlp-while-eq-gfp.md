# While liberal preconditions are greatest fixed points

For any IMP guard $b$, body $c$ and
assertion $Q$, the set of states satisfying $\operatorname{wlp}(\mathrm{while}\ b\ c, Q)$ is the
greatest fixed point, for inclusion, of the guarded liberal while transformer $F$ (`whileStep`),

$$F(I) = \{s : (b(s) = \mathrm{false} \Rightarrow Q(s)) \land
  (b(s) = \mathrm{true} \Rightarrow \operatorname{wlp}(c, \mathbf{1}_I)(s))\},$$

where $\mathbf{1}_I$ is the membership predicate $t \mapsto t \in I$. No termination is assumed: the
result concerns partial correctness.
