# Attainment of the `2 ^ n - 1` query bound

For every player `i : Player`, there exists a
query tree `t : QueryTree Player ℝ` such that `t.run v = shapleyFormula v i` and
`(t.queries v).length = 2 ^ Fintype.card Player - 1` on every normalized game `v`.
