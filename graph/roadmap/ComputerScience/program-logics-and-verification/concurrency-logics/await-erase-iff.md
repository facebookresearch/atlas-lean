# Visible outcomes of one `await` after auxiliary erasure

Suppose `A` is auxiliary for
`await g c` and the two initial states `s` and `t` agree outside `A`. For any observation `o`,
`await g c` can run from `s` and finish in a state agreeing with `o` outside `A` if and only if
the erased await can do so from `t`. In either program a false guard gives no step; a true guard
runs the whole loop-free body as a single, uninterrupted `BigStep` execution.
