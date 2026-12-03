# Pointwise characterization of a split-horizon or poison-reverse round

For destination
`y`, after masking each advertisement only to its sender's recorded next hop, add the cost from
receiver to sender to obtain a candidate. The destination has new estimate zero and no next hop.
Off the destination, a receiver with no new next hop has infinite estimate and all adjacent
candidates are infinite (including the case of no neighbors). A receiver with new next hop `v`
has a finite estimate equal to the candidate through `v`, an adjacent vertex, and no larger than
any adjacent candidate. These conditions are necessary and sufficient.
