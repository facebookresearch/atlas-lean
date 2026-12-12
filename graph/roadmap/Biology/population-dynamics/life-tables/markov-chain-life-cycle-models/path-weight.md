# Weight of a chain path

For the transient matrix `U`, `pathWeight U j l` is the weight
of the path from stage `j` through the living stages `l = [x_1, …, x_{k-1}]` followed by
absorption: the product of the entries `U x_{t+1} x_t` along the path times
`1 - ∑ i, U i x_{k-1}` at its last stage (`1 - ∑ i, U i j` when `l = []`).
