# Las Vegas to monte Carlo

If `T` is Las Vegas for `answer` (`LasVegasOn`), its expected number of clock steps
(`DDGTree.expectedCost` at bias $1/2$ with unit charges) is at most $B$, and $c \ge 0$ (dropping $c > 0$ is derived here), then with
$k = \lfloor c B \rfloor$ the truncation of `T` at budget $k$ with fallback `d` is Monte Carlo for
`answer` with budget $k$ and error $c^{-1}$ (`MonteCarloOn`): it stops by step $k$ on every tape,
not just with high probability, and its answer after $k$ steps differs from `answer` with
probability at most $c^{-1}$.
