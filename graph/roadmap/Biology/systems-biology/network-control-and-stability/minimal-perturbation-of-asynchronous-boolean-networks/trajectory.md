# Trajectory

A finite trajectory of `t` steps starts at a state of `A` with activated genes set to
`true` and repressed genes set to `false` by `P`. Each step updates one gene using its
regulation function in `f`, with fixed genes instead assigned their prescribed level.
Updates that leave the state unchanged are allowed. Zero steps are allowed, and values
of `path` after index `t` are unconstrained.
