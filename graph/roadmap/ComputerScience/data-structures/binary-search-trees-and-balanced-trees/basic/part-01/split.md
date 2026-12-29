# Split

`split x t = (l, b, r)`: for a search tree `t` (the `bst t` premise of
`split_set`), `l` holds the elements `< x`, `r` the elements `> x`, and `b`
says whether `x` was present (book §10.2). The recursive result is bound
once with `let`, so each visited level makes at most one recursive call and
at most one `join` (calling it separately for each projection would be
exponential). `JoinData` bounds no cost of `join`, so this counts calls; it
is not a bound on the total work.
