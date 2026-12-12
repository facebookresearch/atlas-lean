# Price Function Definitions

The data of price reweighting on a directed graph with real edge weights `w`, each item fixed by
its defining equation: the reduced weight `w e + φ a - φ b` of an edge `e` from `a` to `b` under a
price function `φ` (reweighting by `φ` and then by `ψ` is reweighting by `φ + ψ`); nonnegative
(`0 ≤ w e`) and negative (`w e < 0`) edges; feasible prices (every reduced weight nonnegative),
valid prices (reduced weights nonnegative on the originally nonnegative edges) and prices that
neutralize an edge (the edge is negative and its reduced weight is nonnegative); and equivalence of
weightings (the same shortest walks and the same total weight on every directed cycle) and weak
equivalence (the same shortest walks, and a negative cycle under both or neither), under which `w`
is weakly equivalent to `c * w` for every `c > 0`.

Sources: Donald B. Johnson (JACM 1977); Bernstein, Nanongkai and Wulff-Nilsen (FOCS 2022,
arXiv:2203.03456); Bringmann, Cassis and Fischer (FOCS 2023, arXiv:2304.05279); Huang, Jin and
Quanrud (SODA 2025, arXiv:2407.04872).
