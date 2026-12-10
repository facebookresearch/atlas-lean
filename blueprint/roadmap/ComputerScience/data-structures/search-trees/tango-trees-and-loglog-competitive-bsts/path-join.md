# Joining an upper and a lower auxiliary path

The result path is `upper.path` followed by
`lower.path`. There are keys `lo` and `hi` of `lower.tree` bounding all its keys, so they are its
least and greatest keys (hence `lower.tree` is nonempty), such that splitting `upper.tree` below
`lo` and then at-or-below `hi` yields an empty middle piece, and the result tree concatenates the
left piece, `lower.tree` and the right piece.
