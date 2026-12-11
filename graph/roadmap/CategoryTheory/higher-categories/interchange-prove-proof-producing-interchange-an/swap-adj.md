# Swap Adj

Check whether two adjacent layers have disjoint strand intervals and, if so,
return the swapped pair with updated left positions. The first case handles
`y` strictly to the right of `x` (`y.pos ≥ x.pos + x.tgtW`), the second case
handles `y` to the left (`y.pos + y.srcW ≤ x.pos`). Width changes are accounted
for by adjusting `pos` with `srcW`/`tgtW`.
