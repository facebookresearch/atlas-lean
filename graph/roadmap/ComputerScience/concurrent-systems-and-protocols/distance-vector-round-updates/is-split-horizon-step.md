# Split-horizon or poison-reverse round

For a fixed destination `y`, let `D` be the old
estimates and `hop` the old optional next hops. In the round on `G` with natural-number link
costs `c`, receiver `x` uses `step` with the estimate from `v` replaced by `⊤` exactly when
`hop v = some x`. No earlier advertisement is reused. The new estimate `D' x` is zero at `y`
and otherwise the minimum of link cost plus effective advertisement over the neighbors of `x`,
with the empty minimum equal to `⊤`. The new next hop `hop' x` is absent at `y` and at every
infinite estimate; otherwise it is any neighbor attaining that minimum. The old tables are
inputs, with no requirement that an old next hop is still adjacent after a link failure.

## Sources

- Alex C. Snoeren, *Distance-vector Routing*, CSE 123, Fall 2010, slides 5 and 15.
