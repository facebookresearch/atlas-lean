# Local steps

A local step `(s, B) →[(a, op)] (s', B')`: the transition function maps
`(s, a)` to `(op, s')`, and the owned locks update according to `op`: unchanged for `nop`,
gaining `t` for `acq t` (which requires `t ∉ B`), and losing `t` for `rel t` (which requires
`t ∈ B`). A process that tries to acquire a lock it owns, or to release one it does not own, has
no step: it blocks.
