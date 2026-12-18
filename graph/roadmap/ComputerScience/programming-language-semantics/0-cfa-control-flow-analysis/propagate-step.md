# One iteration of propagation

For the pair `(t, x)` just removed from the worklist,
`s.propagateStep t x` calls `addEdge y z` for every registered pair `(y, z)` of `x.cond(t)`, and
then adds the token `t` to every successor of `x`.
