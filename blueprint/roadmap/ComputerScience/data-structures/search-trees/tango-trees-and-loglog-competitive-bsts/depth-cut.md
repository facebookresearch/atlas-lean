# Cutting an auxiliary tree at a reference depth

`upper` keeps the path nodes of `a` at
depth at most `depth` and `lower` keeps those strictly deeper; their trees hold exactly the keys
of `a` whose cached depths satisfy the same bounds, and both trees are valid. Either lower's path
is empty (`lower.path = []`), with `upper.tree = a.tree` and `lower.tree = .empty`, or there are
keys `lo` and `hi` of `lower.tree` bounding all its keys, so they are its least and greatest keys,
such that splitting `a.tree` below `lo` and then at-or-below `hi` isolates `lower.tree`, and
`upper.tree` concatenates the two sides.
