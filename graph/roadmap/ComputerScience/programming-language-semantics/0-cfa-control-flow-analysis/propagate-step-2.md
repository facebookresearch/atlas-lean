# Charged propagation step

For the pair `(t, x)` removed from the work-list,
`propagateStep s t x` calls `addEdge` for every pending pair `(y, z)` of `x.cond(t)`, starting
from charge `2`, and then adds `t` to every successor of `x` with `addToken`, both charged as
`fold`s.
