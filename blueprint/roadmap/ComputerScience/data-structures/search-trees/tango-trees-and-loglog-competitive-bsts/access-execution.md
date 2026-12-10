# Execution of a tango access

`AccessExecution P ops history x s address u changes`
describes the rest of an access to `x` from position `address` of the linked tree of `s`, ending
in `u` and recording its `Switch` steps in `changes`. It is `found` when the linked tree holds `x`
at `address`, leaving the state unchanged with no changes; it is `descend` when the linked tree
holds another key at `address`, continuing at the child selected by comparison with `x`; it is
`switch` when `address` holds a key of the component containing `parent` at or below that
component's root, performing the `Switch` for the new preferred child and resuming at the root of
the component of `parent` in the new state. It permits repeated switches and switches where no
preferred child changed. A full access starts at the root `[]`, as used in
`TangoTree.access_correct`,
which separately requires distinct parents and exactly the parents whose preferred child changed.
