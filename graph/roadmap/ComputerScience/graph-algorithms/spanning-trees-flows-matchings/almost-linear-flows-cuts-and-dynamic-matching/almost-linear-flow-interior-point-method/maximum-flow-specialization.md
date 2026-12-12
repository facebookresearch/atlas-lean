# Integral minimum-cost flow setup and maximum-flow specialization

`IsIntegralInstance` specifies finite integer data with `|V| ≤ |E|`, total demand zero,
`lower ≤ upper`, bounds `U, C ≥ 1`, capacities and demands bounded by `U` and costs by `C`, while
`IsFeasibleFlow` allows real vectors. `IsOptimalValue` records an
attained least cost, and `IsMinimumCostFlow` records a feasible flow attaining it.
The bounds do not stipulate a polynomial exponent or guarantee feasibility.

For distinct source and sink, a network with `|V| ≤ |E|` and integer capacities
`1 ≤ cap e ≤ U` with `U ≥ 1`, adding a separately labelled arc `t → s` with upper
capacity `mU`, where `m = |E|` is the number of original arcs, and cost `-1`, and zero
demands, lower capacities, and original costs, reduces maximum flow to minimum cost. The
resulting data have bounds `mU` and `1`. Aggregation over parallel arcs agrees with the
vertex-pair feasible-flow prerequisite, and every feasible vertex-pair flow lifts to bounded
edge flows. A flow on the augmented network is feasible exactly when its restriction to the
original arcs is an edge `s`-`t` flow (`IsEdgeSTFlow`) and its return flow is nonnegative and
equals that flow's value (source net outflow); its objective is the negative of the return
flow. Optimal values and attaining flows correspond to maximum flow values.

Li Chen, Rasmus Kyng, Yang P. Liu, Richard Peng, Maximilian Probst Gutenberg, and
Sushant Sachdeva, *Maximum Flow and Minimum-Cost Flow in Almost-Linear Time*,
FOCS (2022), arXiv:2203.00671.
Jan van den Brand, Li Chen, Rasmus Kyng, Yang P. Liu, Richard Peng, Maximilian
Probst Gutenberg, Sushant Sachdeva, Aaron Sidford, *A Deterministic Almost-Linear
Time Algorithm for Minimum-Cost Flow*, FOCS (2023), arXiv:2309.16629.
