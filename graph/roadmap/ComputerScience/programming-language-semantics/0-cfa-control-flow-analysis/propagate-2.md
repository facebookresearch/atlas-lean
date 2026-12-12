# Charged propagation with fuel

`propagate n r` runs at most `n` iterations of the
propagation loop. While the work-list is nonempty and fuel remains, it removes the first pair
`(t, x)`, performs `propagateStep` and adds `3` plus the step's charge. It stops, adding `1`,
when the work-list is empty or the fuel is exhausted; in the second case the work-list may be
nonempty.
