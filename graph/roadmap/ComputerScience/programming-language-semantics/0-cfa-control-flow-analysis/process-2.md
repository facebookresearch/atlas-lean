# Charged processing of a constraint

For `mem t x`, `process n s` adds `t` to `x` with
`addToken`, adds `1` and propagates with fuel `n`. For `cond t x y z`, if `t ∈ x.sol`, it calls
`addEdge s y z`, adds `2` and propagates with fuel `n`; otherwise it stores `(y, z)` in
`x.cond(t)` with charge `6`.
