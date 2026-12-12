# Occupancy count along a path

`occCount j l i` is the number of time steps the path
`l` from the starting stage `j` spends in stage `i`: the count of `i` in `j :: l` (the
states at times `0, …, k - 1` for a path of length `k - 1`, absorbed at time `k`).
