# Step of the event-driven system of interacting trajectories

From a state at the time
$\tau$, in which the indices $1, \ldots, b$ are born, move every alive index $i$ (born and not dead)
linearly to the height $x_i = h_i + v_i (\tau' - \tau)$ at the time $\tau'$, and keep the height of
every other index. The state at $\tau'$ is then:

* if $b < n$ and $\max(\tau, t_{b+1}) = \tau'$, the index $b + 1$ is born, with height $0$ and slope
  $a_{b+1}$;
* the alive indices with a negative slope and $x_i = 0$ die, with slope $0$;
* if some alive index with a positive slope has $x_i = 1$, let $v^*$ be the largest slope of the
  alive indices with $x_i = 1$; every alive index with $0 < x_i \le 1$ has its slope reduced by
  $v^*$;
* every other height is $x_i$, and every other slope is unchanged.

The step is meant at the next event time but is defined at every $\tau'$.

## Sources

- introduced here, for the dynamics of Friedl, Nemkin and Tóbiás (Random Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Definition 2.1 and Equation (4); numbering of arXiv:2502.11561v4 (the version read)), which are stated there for the continuous piecewise linear trajectories of an ordered input.
