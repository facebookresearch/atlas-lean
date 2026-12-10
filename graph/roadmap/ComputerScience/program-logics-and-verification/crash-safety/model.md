# Laws of the asynchronous disk model

For a disk of size `size` with values of type
`Value`, a read returns the latest value. A write of `w` changes only the addressed block, from
latest value `v` and history `S` to latest value `w` and history `S ∪ {v}`. Both operations fail
at missing or out-of-range addresses. A completed sync keeps every allocated block's latest
value and empties its history, leaving missing blocks missing. A post-crash disk is possible
exactly when each missing block stays missing and each allocated block with latest value `v` and
history `S` independently becomes a block with latest value `u` and empty history for some
`u ∈ {v} ∪ S`. For any recovery relation `R`, crash followed by recovery relates `d` to `d'`
exactly when some crash outcome `c` of `d` satisfies `R c d'`.
