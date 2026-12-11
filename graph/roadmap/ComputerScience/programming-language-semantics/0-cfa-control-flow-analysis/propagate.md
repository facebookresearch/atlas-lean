# Propagation with fuel

`s.propagate n` runs at most `n` iterations of the source's loop
`propagate`: while the worklist is nonempty, it removes its first pair `(t, x)` and performs
`propagateStep t x`.
