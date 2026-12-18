# Wright–Fisher birth in tree sequence tables

For tree sequence tables `T` on `[0, L)`, a
time `t`, a crossover position `x` with `0 < x < L` and rows `a` and `b` of the node table, the
tables obtained from `T` by appending a new node `u`, the next row of the node table, with birth
time `t`, and the two edges `(0, x, a, u)` and `(x, L, b, u)`: `u` inherits `[0, x)` from `a` and
`[x, L)` from `b` (Kelleher, Thornton, Ashander and Ralph 2018, Algorithm W, step W4). The site and
mutation tables are unchanged.
