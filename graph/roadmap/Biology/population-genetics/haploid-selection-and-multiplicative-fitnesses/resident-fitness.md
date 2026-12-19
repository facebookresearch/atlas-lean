# Resident fitness of interacting trajectories

The resident fitness $f(s)$: the sum, over the
steps of the run up to the last of the states $0, \ldots, 3 n + 2$ whose time is at most $s$, of the
reduction $v^*$ of each step at which some alive index with a positive slope reaches height $1$, and
$0$ for the other steps.

## Sources

- introduced here, for the resident fitness of Friedl, Nemkin and Tóbiás (Random Structures & Algorithms 69 (2026) e70087, https://doi.org/10.1002/rsa.70087, Definition 2.2, Equation (6); numbering of arXiv:2502.11561v4 (the version read)), which is stated there as $f(0) = 0$, an upward jump $\max\{v_i(r-) : h_i(r) = 1\}$ at each resident change time $r$ and constancy in between, for the trajectories of an ordered input.
