# Truncated Density

Depth-`n` first-event density: `0` at depth `0`. At depth `n + 1`, a leaf contributes
`noEvent b d t` plus hidden births integrated over `[0, t]`; a node at age `x` contributes
`b * noEvent b d (t - x)` times both daughters' densities at `x`, plus hidden births
integrated over `[0, t - x]` with extinction after `t - s`. At a visible bifurcation the
two ordered daughters evolve independently; density is with respect to Lebesgue measure on
visible bifurcation ages for a fixed planar topology.
