# Pure Bayes–Nash equilibrium

A pure plan `σ` assigns an action to each type of each
player. It is an equilibrium when `σ i t` minimizes interim expected cost (`interimCost`)
over the entire fixed action set `S i` for every player `i` and every type `t`, including
types with zero prior mass. This is the independent, pure-strategy cost version of
Roughgarden, §2.1, equation (1); `bayesianCostGame_spec` states the pointwise form.
