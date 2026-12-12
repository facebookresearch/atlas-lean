# Lower bound on the number of queries, counted with repetition

If a query tree `t`
returns `shapleyFormula v i` exactly on every normalized game `v : CoopGame Player`, then on every
game `v` its run makes at least `2 ^ Fintype.card Player - 1` queries, counted with repetition.
