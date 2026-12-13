# Rebuilt

`after` is a rebuild of `before` when some duplicate-free order of exactly the live keys of
`before`, inserted one by one into the empty table, produces `after`, and `after` has the same
live keys as `before`, no tombstones, and is valid.
