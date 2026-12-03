# Finite-horizon reachability matrix

The column with index `(j, a)` is column `a`
of `A ^ j * B`, so the `N` blocks are `[B, A * B, …, A ^ (N - 1) * B]` in order.
At `N = 0` there are no columns. This is Sontag's equation (3.1) with `N` in place of `n`,
over any semiring.
