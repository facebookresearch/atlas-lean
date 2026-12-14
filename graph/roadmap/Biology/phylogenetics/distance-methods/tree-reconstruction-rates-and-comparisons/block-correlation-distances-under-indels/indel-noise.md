# Indel Noise

Noise space of the indel fork: one unit-interval draw per
`(branch, site, heap address, event step, coordinate)` tuple. Coordinates `0`,
`1` and `2` drive the substitution, deletion and insertion clocks of one
event; coordinate `3` draws uniform states for insertions and root sites.
Each site uses its own site index. The noise is laid out so that fresh heap addresses
(`2 * addr + 1`, `2 * addr + 2`) and incremented steps keep every event's draws disjoint;
this is not proved here.
