# Transition probability

For a family of paths `X` indexed by initial conditions, a
probability `P`, a time `t` and an initial condition `x`, `P(t, x, ·)` is the image measure of
`P` under `ω ↦ Xˣ(t)(ω)`, that is `Measure.map (fun ω => X x ω t) P`, the zero measure when that
map is not almost everywhere measurable.
