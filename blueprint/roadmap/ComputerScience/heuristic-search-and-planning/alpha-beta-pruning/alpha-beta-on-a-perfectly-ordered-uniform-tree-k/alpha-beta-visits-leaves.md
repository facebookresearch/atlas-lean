# The examined leaves are the evaluated leaves

Let `t` be a uniform tree of depth `d` at
the position `pos`. For every player `p` and window `[a, b]`, the examined positions of length
`pos.length + d` (the leaves of `t`) are exactly as many as the leaves that `alphaBeta p a b t`
evaluates, that is, its cost `(alphaBeta p a b t).time`.
