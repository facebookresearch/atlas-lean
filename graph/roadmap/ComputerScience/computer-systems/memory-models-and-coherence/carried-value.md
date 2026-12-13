# Carried Value

The value carried into the next epoch after `past`: start at `initial`, visit the snapshots of
`past` earliest first, and replace the current value by the snapshot's `endWriteValue` when some
core can write in it, leaving it unchanged otherwise. Read-only epochs leave the carried value
unchanged, including before the first write.
