# Get Min

The `Option`-valued stored-root operation, defined by
`getMin none = none` and `getMin (some (.mk x hs)) = some x` for every
`x` and `hs`. It requires no ordering or invariant premise, and the
definition alone does not assert that `x` is least.
