# Scan

Scan the letters of the final list argument with the supplied `endWord` and predicate `hit`.
This raw function adds no padding and forces no trigger. If `endWord` has length `w` and is
accepted by `hit`, the first field extends through the first accepted width-`w` window, and the
second lists full phrase occurrences starting at that window. For an arbitrary terminal word
only the recursion is specified; in particular, `scan` returns `(endWord, [])` at the endpoint.
