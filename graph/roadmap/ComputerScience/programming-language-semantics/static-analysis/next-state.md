# Next State

The successor of state `(x, W)` for a specified node `i`. If `f x i = x i`,
leave `x` unchanged and erase `i` from `W`. Otherwise update `x i` to `f x i`
and union `dep i` into `W.erase i`. Membership of `i` in `W` is not required
by this definition; it is required for an algorithm step.
