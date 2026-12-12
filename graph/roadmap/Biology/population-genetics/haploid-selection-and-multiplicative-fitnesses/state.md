# Run of the event-driven system of interacting trajectories

The state after $m$ steps from
the initial state, at the time $0$, in which the index $0$ has height $1$, every other index height
$0$, every slope is $0$, nothing is born and nothing is dead. Each step goes to the least of: the
next birth time $\max(\tau, t_{b+1})$ when the indices $1, \ldots, b$ are born and $b < n$; the
times $\tau + (1 - h_i) / v_i$ of the alive indices with $v_i > 0$; the times $\tau + h_i / (-v_i)$
of the alive indices with $v_i < 0$. When there is no such time, the state is left unchanged.

## Sources

- introduced here, for the system of interacting trajectories of Friedl, Nemkin and Tóbiás (Random Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Definition 2.1; numbering of arXiv:2502.11561v4 (the version read)), which is stated there for an ordered input.
