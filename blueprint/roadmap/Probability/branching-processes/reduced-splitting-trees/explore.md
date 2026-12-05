# Explore

Explore the plane tree from binary address `v`, birth time `b` and current time `s`, up to
horizon `T`. Fuel zero returns `none` (unexplored, not a surviving tip). With fuel `d+1`,
let `t` be the birth clock for rate `birth(y)` and budget `u(v,false)`, and `z` the death
clock for `μ(y,y−b)` and budget `u(v,true)`, both started at `s`.

If `T ≤ min(t,z)`, return `some []`: even a ring exactly at `T` leaves a tip. Otherwise,
if `t < z`, explore with fuel `d` from time `t` on the left at `2v+1` (mother, birth time
`b`) and on the right at `2v+2` (daughter, birth time `t`). Graft their surviving lists
at depth `T−t`. In every other case return `none`, including a pre-horizon tie.

## Sources

- A. Lambert, *The genealogy of a sample from a binary branching process*, arXiv:1710.02220v1, pp. 2–4, properties (⋆) and Figure 1 (model and orientation, not the fuel convention).
