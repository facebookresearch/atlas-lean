# Weight of a chain path

For the transient matrix `U`, `pathWeight U j l` is the
probability that an individual starting in stage `j` visits the living stages
`l = [x_1, …, x_{k-1}]` and is then absorbed: the product of the one-step probabilities
`U x_{t+1} x_t` along the path times the death probability `1 - ∑ i, U i x_{k-1}` at its
last stage (`1 - ∑ i, U i j` when `l = []`, immediate absorption). Under `0 ≤ U` with
column sums at most `1`, these are the path probabilities of the absorbing chain.
