# Killed Run

Starting at `a`, follow the ports `j` of a list of pairs `(j, s)`, one step per entry, and stop
right after the first entry with `s = 0`. The result is `some (b, edges)`, where `b` is the vertex
reached and `edges` lists the traversed pairs (vertex, port) in order, or `none` when no entry has
`s = 0`. The value `0` of `s` marks the stop.
