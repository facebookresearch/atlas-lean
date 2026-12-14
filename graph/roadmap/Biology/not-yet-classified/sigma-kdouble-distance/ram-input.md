# Ram Input

Read-only word-RAM input: the family count, the two adjacency-list lengths, and the
endpoints of the indexed singular or duplicated edge. Endpoint `0` or `1` selects its
first or second coordinate. Out-of-range reads return zero. The reused machine calls
these fields `rowCount` (families), `siteCount` and `depth` (list lengths), and `row`
and `allele` (the two lists' indexed edge endpoints).
