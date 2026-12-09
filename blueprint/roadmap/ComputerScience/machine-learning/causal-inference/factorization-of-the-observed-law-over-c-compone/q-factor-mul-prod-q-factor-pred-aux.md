# Q-factor as a product of conditional Q-factors, inductive step

For a set `H` of observed
nodes, any ordering `σ` of the observed nodes and a bound `m`: if `T` is contained in the nodes of
`H` ranked below `m` and no bidirected edge of the latent projection joins `T` to the other such
nodes, then `Q[T](v) * ∏ i ∈ T, Q[H_{<i}](v) = ∏ i ∈ T, Q[{i} ∪ H_{<i}](v)`, where `H_{<i}` is the
set of nodes of `H` ranked below `i` by `σ`. This is the prefix form of
`qFactor_mul_prod_qFactor_pred`.
